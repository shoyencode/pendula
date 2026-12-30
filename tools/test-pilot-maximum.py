"""Confront the Ubuntu ELF pilot, UnitK.run, and fixed expectations."""

from dataclasses import dataclass
import hashlib
import json
import os
import platform
from pathlib import Path
import stat
import subprocess
import sys


ROOT = "Demo::maximum"
SOURCE = "examples/Demo.pdl"
BODY = b"  if a >= b then a else b"
SUCCESSOR = "Precise::successor"
KEEP = "Precise::incrementOrKeep"
PRECISE = "examples-precise/Precise.pdl"
SUCCESSOR_BODY = b"  if n = 2147483647 then error(Limit) else ok(n + 1)"
SUCCESSOR_NEXT = b"  ensures next: n < 2147483647 implies result = ok"
LEAN = ["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", "--run",
        "tools/PilotMaximum.lean"]
GCC = ["gcc", "-std=c11", "-O0", "-g", "-Wall", "-Wextra", "-Werror", "-pedantic"]
TIMEOUT = 120
V1 = (
    (("2", "3"), 3),
    (("-1", "2"), 2),
    (("-3", "-3"), -3),
    (("2147483647", "-2147483648"), 2147483647),
    (("-2147483648", "2147483647"), 2147483647),
    (("256", "255"), 256),
    (("-2147483648", "-2147483648"), -2147483648),
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def append_log(out, filename, **facts):
    with (out / filename).open("a", encoding="utf-8") as log:
        log.write(json.dumps(facts) + "\n")


def record_command(out, name, args, status, **facts):
    append_log(out, "commands.jsonl", name=name, cwd=os.getcwd(), argv=args,
               status=status, stdout=name + ".stdout", stderr=name + ".stderr", **facts)


def command(out, name, args):
    args = [str(arg) for arg in args]
    env = {**os.environ, "LC_ALL": "C"}
    result = subprocess.run(args, capture_output=True, env=env, timeout=TIMEOUT)
    stdout = out / (name + ".stdout")
    stderr = out / (name + ".stderr")
    stdout.write_bytes(result.stdout)
    stderr.write_bytes(result.stderr)
    record_command(out, name, args, result.returncode)
    return result


def success(result, case):
    require(result.returncode == 0 and not result.stderr,
            f"{case}: commande en échec (voir stdout et stderr)")
    return result.stdout


def observation(raw, case):
    require(raw.count(b"\n") == 1 and raw.endswith(b"\n"),
            f"{case}: un seul enregistrement complet est attendu")
    return json.loads(raw)


@dataclass(frozen=True)
class Image:
    path: Path
    sha256: str


class ObservationError(Exception):
    def __init__(self, outcome, detail):
        super().__init__(detail)
        self.outcome = outcome


def image_digest(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise OSError(f"{path}: fichier ordinaire attendu")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pin_image(out, path):
    image = Image(path.absolute(), image_digest(path))
    append_log(out, "images.jsonl", path=str(image.path), expected_sha256=image.sha256,
               origin="private-campaign")
    return image


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("champ JSON dupliqué")
    return fields


def reject_constant(token):
    raise ValueError(f"constante JSON invalide : {token}")


def elf_record(raw):
    if not raw:
        raise ObservationError("missing-output", "stdout vide")
    first_lf = raw.find(b"\n")
    if first_lf == -1:
        raise ObservationError("truncated-output", "LF terminal absent")
    if first_lf != len(raw) - 1:
        raise ObservationError("extra-output", "octets après le premier LF")
    try:
        text = raw[:-1].decode("utf-8").lstrip(" \t\r")
        decoder = json.JSONDecoder(object_pairs_hook=unique_fields, parse_constant=reject_constant)
        record, end = decoder.raw_decode(text)
    except (ValueError, RecursionError) as exc:
        raise ObservationError("malformed-output", f"enregistrement UTF-8/JSON invalide : {exc}") from exc
    if text[end:].strip(" \t\r"):
        raise ObservationError("extra-output", "octets après le premier objet JSON")
    if not isinstance(record, dict):
        raise ObservationError("invalid-record", "objet JSON attendu")
    return record


def is_i32(value):
    return type(value) is int and -(2**31) <= value < 2**31


def nonempty_string(value):
    return isinstance(value, str) and bool(value)


def elf_outcome(record, entry):
    fields = record.keys()
    value = record.get("value")
    kind = record.get("kind")
    if entry == SUCCESSOR:
        if kind == "ok" and fields == {"kind", "value"} and is_i32(value):
            return "result", 0
        if kind == "error" and fields == {"kind", "reason"} and nonempty_string(record["reason"]):
            return "business-error", 0
    elif fields == {"value"} and is_i32(value):
        return "result", 0

    tag = record.get("tag")
    if tag == "ARGUMENT" and fields == {"tag"}:
        return "k2-diagnostic", 1
    if tag == "ARITY" and fields == {"tag", "owner"} and record["owner"] == entry:
        return "k2-diagnostic", 1

    site = {"tag", "file", "line", "column"}
    has_site = (nonempty_string(record.get("file"))
                and all(type(record.get(key)) is int and record[key] > 0 for key in ("line", "column")))
    if has_site:
        if fields == site and (tag == "EVAL_LIMIT" or (tag == "OVERFLOW" and entry != ROOT)):
            return "k2-diagnostic", 1
        owners = (entry, SUCCESSOR) if entry == KEEP else (entry,)
        if ((tag == "POSTCONDITION" or (tag == "PRECONDITION" and entry != ROOT))
                and fields == site | {"owner", "clause"} and record["owner"] in owners
                and nonempty_string(record["clause"])):
            return "k2-diagnostic", 1
    raise ObservationError("invalid-record", f"forme hors du protocole privé pour {entry}")


def observe_elf(out, name, image, inputs, entry, timeout=TIMEOUT):
    args = [str(image.path), *inputs]
    env = {**os.environ, "LC_ALL": "C"}
    facts = dict(entry=entry, origin="private-campaign", expected_sha256=image.sha256,
                 observed_sha256=None, launched=False, timeout_seconds=timeout)
    stdout_path, stderr_path = out / (name + ".stdout"), out / (name + ".stderr")
    status = None
    try:
        # File-backed capture keeps the original bytes even when we stop the child.
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            try:
                facts["observed_sha256"] = image_digest(image.path)
            except OSError as exc:
                raise ObservationError("image-unreadable", str(exc)) from exc
            if facts["observed_sha256"] != image.sha256:
                raise ObservationError("image-mismatch", "empreinte différente de la construction")
            try:
                process = subprocess.Popen(args, shell=False, stdout=stdout, stderr=stderr, env=env)
            except OSError as exc:
                facts["errno"] = exc.errno
                raise ObservationError("launch-failed", str(exc)) from exc

            facts["launched"] = True
            with process:
                try:
                    status = process.wait(timeout=timeout)
                except subprocess.TimeoutExpired as exc:
                    process.kill()
                    facts["status_after_timeout"] = process.wait()
                    raise ObservationError("timeout", f"délai de {timeout} s dépassé") from exc
        if status < 0:
            facts["signal"] = -status
            raise ObservationError("signal", f"fin par signal {-status}")
        if status not in (0, 1):
            raise ObservationError("incompatible-status", f"statut {status} hors du protocole")
        record = elf_record(stdout_path.read_bytes())
        outcome, required_status = elf_outcome(record, entry)
        if status != required_status:
            raise ObservationError("incompatible-status", f"statut {status}, {required_status} requis")
        if stderr_path.stat().st_size:
            raise ObservationError("unexpected-stderr", "stderr non vide")
        facts.update(outcome=outcome, observation=record)
        return status, record
    except ObservationError as exc:
        facts.update(outcome=exc.outcome, error=str(exc))
        raise
    except OSError as exc:
        facts.update(outcome="collection-failed", error=str(exc), errno=exc.errno)
        raise ObservationError("collection-failed", str(exc)) from exc
    finally:
        record_command(out, name, args, status, **facts)


def pilot_args(action, source, entry):
    return [*LEAN, action, *([] if entry == ROOT else [entry]), source]


class BuildError(Exception):
    def __init__(self, stage, reason):
        super().__init__(f"{stage}: {reason}")
        self.stage = stage
        self.reason = reason


def build_elf(out, case, source, entry=ROOT, run=command):
    def checked(stage, args):
        result = run(out, stage, args)
        if result.returncode != 0:
            raise BuildError(stage, "command-failed")
        if result.stderr:
            raise BuildError(stage, "unexpected-stderr")
        return result.stdout

    c, obj, elf = (out / (case + ext) for ext in (".c", ".o", ".elf"))
    emitted = checked(case + "-emit", pilot_args("emit", source, entry))
    if not emitted:
        raise BuildError(case + "-emit", "missing-c")
    c.write_bytes(emitted)
    checked(case + "-cc", [*GCC, "-c", c, "-o", obj])
    checked(case + "-ld", ["gcc", "-fuse-ld=bfd", obj, "-o", elf])
    inspections = {}
    for path in (obj, elf):
        stage = path.name + "-readelf"
        report = checked(stage, ["readelf", "-W", "-h", "-l", "-d", "-r", "-s", path])
        header = dict(line.strip().split(b":", 1) for line in report.split(b"\n\n", 1)[0].splitlines()
                      if b":" in line)
        if (header.get(b"Class", b"").strip() != b"ELF64"
                or header.get(b"Machine", b"").strip() != b"Advanced Micro Devices X86-64"):
            raise BuildError(stage, "wrong-elf-architecture")
        kind = header.get(b"Type", b"").split(maxsplit=1)
        allowed = (b"REL",) if path == obj else (b"DYN", b"EXEC")
        if not kind or kind[0] not in allowed:
            raise BuildError(stage, "wrong-elf-type")
        facts = dict(report=stage + ".stdout", elfClass="ELF64", machine="x86_64",
                     type=kind[0].decode("ascii"))
        if path == elf:
            interpreter = "/lib64/ld-linux-x86-64.so.2"
            if f"[Requesting program interpreter: {interpreter}]".encode("ascii") not in report:
                raise BuildError(stage, "wrong-elf-interpreter")
            facts["interpreter"] = interpreter
        inspections[path.name] = facts
    return elf, inspections


def build(out, case, source, entry=ROOT):
    try:
        elf, _ = build_elf(out, case, source, entry)
    except BuildError as exc:
        raise SystemExit(f"{exc} (voir commands.jsonl et les sorties brutes)") from exc
    return pin_image(out, elf)


def expected_observation(out, case, entry, source, status, expected, args=None):
    with (out / "expectations.jsonl").open("a", encoding="utf-8") as log:
        log.write(json.dumps(dict(case=case, entry=entry, source=source, args=args,
                                  status=status, observation=expected)) + "\n")


def compare(out, case, source, image, args, status, expected, entry=ROOT):
    expected_observation(out, case, entry, source, status, expected, args)
    name = f"{case}-k2"
    result = command(out, name, [*pilot_args("oracle", source, entry), "--", *args])
    require(result.returncode == status and not result.stderr, f"{name}: statut/stderr inattendu")
    actual = observation(result.stdout, name)
    require(actual == expected and ("value" not in expected or type(actual["value"]) is int),
            f"{name}: attendu {expected!r}, observé {actual!r}")

    name = f"{case}-elf"
    try:
        actual_status, actual = observe_elf(out, name, image, args, entry)
    except ObservationError as exc:
        raise SystemExit(f"{name}: {exc.outcome}: {exc} (voir commands.jsonl et les sorties brutes)") from exc
    require((actual_status, actual) == (status, expected),
            f"{name}: attendu {status} {expected!r}, observé {actual_status} {actual!r}")
    print(f"{case}: {status} {json.dumps(expected, ensure_ascii=False)}")


def variant(out, name, before, after, source=SOURCE):
    text = Path(source).read_bytes()
    require(text.count(before) == 1, f"{source}: point de mutation absent ou ambigu")
    path = out / (name + ".pdl")
    path.write_bytes(text.replace(before, after))
    return str(path)


def refuse(out, case, source, line, column, clause=None, entry=ROOT, owner=None, detail="+ : I32"):
    expected = dict(tag="PILOT_UNSUPPORTED", owner=owner or entry,
                    file=source, line=line, column=column, detail=detail)
    if clause is not None:
        expected["clause"] = clause
    expected_observation(out, case, entry, source, 1, expected)
    result = command(out, case + "-emit", pilot_args("emit", source, entry))
    require(result.returncode == 1 and not result.stdout, f"{case}: refus sans C attendu")
    actual = observation(result.stderr, case)
    require(actual == expected, f"{case}: attendu {expected!r}, observé {actual!r}")
    print(f"{case}: 1 {json.dumps(expected, ensure_ascii=False)}")


def precise(out):
    successor = build(out, "successor", PRECISE, SUCCESSOR)
    keep = build(out, "increment-or-keep", PRECISE, KEEP)
    for label, arg, result, kept in (
        ("min", "-2147483648", dict(kind="ok", value=-2147483647), -2147483647),
        ("zero", "0", dict(kind="ok", value=1), 1),
        ("max-minus-one", "2147483646", dict(kind="ok", value=2147483647), 2147483647),
        ("max", "2147483647", dict(kind="error", reason="Limit"), 2147483647),
    ):
        compare(out, f"successor-{label}", PRECISE, successor, (arg,), 0, result, SUCCESSOR)
        compare(out, f"keep-{label}", PRECISE, keep, (arg,), 0, dict(value=kept), KEEP)
    compare(out, "successor-arity", PRECISE, successor, (), 1,
            dict(tag="ARITY", owner=SUCCESSOR), SUCCESSOR)
    compare(out, "keep-range", PRECISE, keep, ("2147483648",), 1,
            dict(tag="ARGUMENT"), KEEP)

    source = variant(out, "overflow", SUCCESSOR_BODY, b"  ok(n + 1)", PRECISE)
    elf = build(out, "keep-overflow", source, KEEP)
    compare(out, "callee-overflow", source, elf, ("2147483647",), 1,
            dict(tag="OVERFLOW", file=source, line=7, column=8), KEEP)

    source = variant(out, "bad-post", SUCCESSOR_BODY, b"  ok(n)", PRECISE)
    elf = build(out, "keep-bad-post", source, KEEP)
    for clause, arg, line in (("next", "0", 5), ("atLimit", "2147483647", 4)):
        compare(out, f"callee-post-{clause}", source, elf, (arg,), 1,
                dict(tag="POSTCONDITION", owner=SUCCESSOR, clause=clause,
                     file=source, line=line, column=11), KEEP)

    source = variant(out, "pre-callee", b"  ensures atLimit: n = 2147483647 implies result = error",
                     b"  requires positive: n >= 1;\n"
                     b"  ensures atLimit: n = 2147483647 implies result = error", PRECISE)
    source = variant(out, "pre-order", b"  ensures monotone: result >= n;",
                     b"  requires nonNegative: n >= 0;\n  ensures monotone: result >= n;", source)
    elf = build(out, "keep-pre-order", source, KEEP)
    compare(out, "caller-pre-first", source, elf, ("-1",), 1,
            dict(tag="PRECONDITION", owner=KEEP, clause="nonNegative",
                 file=source, line=12, column=12), KEEP)
    compare(out, "callee-pre-site", source, elf, ("0",), 1,
            dict(tag="PRECONDITION", owner=SUCCESSOR, clause="positive",
                 file=source, line=17, column=8), KEEP)

    source = variant(out, "dead-callee-clause", SUCCESSOR_NEXT,
                     b"  ensures excluded: false implies as_int(n) = as_int(n);\n"
                     + SUCCESSOR_NEXT, PRECISE)
    refuse(out, "dead-callee-clause", source, 5, 35, "excluded", KEEP, SUCCESSOR, "as_int : Int")


def balanced_and(term, count):
    if count == 1:
        return term
    half = count // 2
    return b"(" + balanced_and(term, half) + b" and " + balanced_and(term, count - half) + b")"


def shared_budget(out):
    # At MAX: 6228 visits per added callee precondition (6227 + implies),
    # 34 for the original caller/callee, 15*(20 + 6228) for the probe cases,
    # and 18 for the outer if, 14 and nodes and the caller's pad. Total: 100000.
    cost = balanced_and(b"false", 3114) + b" implies false"
    source = variant(out, "budget-callee", SUCCESSOR_NEXT,
                     b"  requires cost: " + cost + b";\n" + SUCCESSOR_NEXT, PRECISE)
    probe = b"case successor(n) { ok(bind value) => true; error(Limit) => true; }"
    case = b"  case successor(n) {\n    ok(bind value) => value;\n    error(Limit) => n;\n  }"
    source = variant(out, "budget-body", case.replace(b"\n", b"\r\n")
                     if b"\r\n" in Path(source).read_bytes() else case,
                     b"  if " + balanced_and(probe, 15) + b" then\n" + case + b"\n  else n", source)
    clause = b"  ensures monotone: result >= n;"
    pad = b"  requires pad: true and true;\n"
    limit = variant(out, "budget-limit", clause, pad + clause, source)
    over = variant(out, "budget-over", clause, pad + b"  requires extra: true;\n" + clause, source)
    elf = build(out, "budget-limit", limit, KEEP)
    compare(out, "budget-100000", limit, elf, ("2147483647",), 0, dict(value=2147483647), KEEP)
    elf = build(out, "budget-over", over, KEEP)
    compare(out, "budget-100001", over, elf, ("2147483647",), 1,
            dict(tag="EVAL_LIMIT", file=over, line=16, column=21), KEEP)


def require_host():
    require(platform.system() == "Linux" and platform.machine() == "x86_64"
            and "WSL2" in platform.release()
            and 'ID=ubuntu\n' in Path("/etc/os-release").read_text(encoding="utf-8"),
            "Campagne réservée à Ubuntu x86-64 sous WSL 2.")


def main(out):
    require_host()
    out.mkdir(mode=0o700)
    demo = build(out, "demo", SOURCE)
    for i, (args, value) in enumerate(V1, start=1):
        compare(out, f"v1-{i}", SOURCE, demo, args, 0, dict(value=value))

    for clause, body, line in (("upper", b"  a", 4), ("member", b"  99", 5)):
        case = f"v3-{clause}"
        source = variant(out, case, BODY, body)
        elf = build(out, case, source)
        compare(out, case, source, elf, ("2", "3"), 1,
                dict(tag="POSTCONDITION", owner=ROOT, clause=clause,
                     file=source, line=line, column=11))

    compare(out, "v3-arity", SOURCE, demo, ("2",), 1, dict(tag="ARITY", owner=ROOT))
    compare(out, "v3-range", SOURCE, demo, ("2147483648", "3"), 1, dict(tag="ARGUMENT"))
    source = variant(out, "dead-branch", BODY, b"  if true then a else b + 1")
    refuse(out, "dead-branch", source, 7, 25)
    source = variant(out, "clause-rhs", b"result = a or result = b;", b"true or (result + 1) = b;")
    refuse(out, "clause-rhs", source, 5, 35, "member")
    precise(out)
    shared_budget(out)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} NEW_EVIDENCE_DIRECTORY")
    main(Path(sys.argv[1]))
