"""Exercise the private construction command on Ubuntu x86-64/WSL 2."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import sys
from types import SimpleNamespace


PILOT = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("test-pilot-maximum.py"))))
BUILDER = Path(__file__).with_name("build-pilot-linux.py")
STAGES = ["pilot-emit", "pilot-cc", "pilot-ld", "pilot.o-readelf", "pilot.elf-readelf"]


def build(logs, case, out, source, entry, env=None):
    argv = [sys.executable, str(BUILDER), "--entry", entry, "--source", source, "--out", str(out)]
    result = subprocess.run(argv, capture_output=True, env=env, timeout=300)
    (logs / (case + ".stdout")).write_bytes(result.stdout)
    (logs / (case + ".stderr")).write_bytes(result.stderr)
    PILOT.record_command(logs, case, argv, result.returncode)
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence(out, source, entry, revision):
    report = json.loads((out / "build.json").read_bytes())
    PILOT.require(report["formatVersion"] == 1 and report["entry"] == entry
                  and report["revision"] == revision and report["host"]["machine"] == "x86_64"
                  and report["source"] == dict(path=source, sha256=digest(Path(source))),
                  f"{out}: provenance")
    for name in report["artifacts"]:
        PILOT.require(report["artifacts"][name]["sha256"] == digest(out / name),
                      f"{out}: sha256 {name}")
    rows = [json.loads(line) for line in (out / report["commands"]).read_bytes().splitlines()]
    for row in rows:
        PILOT.require((out / row["stdout"]).is_file() and (out / row["stderr"]).is_file(),
                      f"{out}: flux bruts {row['name']}")
    return report, rows


def refusal(logs, case, out, source, entry, revision, stages, env=None):
    result = build(logs, case, out, source, entry, env)
    PILOT.require(result.returncode == 1 and not result.stdout and result.stderr, f"{case}: statut")
    report, rows = evidence(out, source, entry, revision)
    PILOT.require(report["status"] == "refused" and "elfInspection" not in report
                  and report["error"] == dict(stage=stages[-1][0], reason="command-failed")
                  and [(row["name"], row["status"]) for row in rows if row["name"] in STAGES] == stages,
                  f"{case}: etapes de refus")
    return report


def main(out):
    PILOT.require_host()
    out.mkdir(mode=0o700)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    for name, source, entry, cases in (
        ("maximum", PILOT.SOURCE, PILOT.ROOT, (("signed", ("-1", "256"), dict(value=256)),)),
        ("successor", PILOT.PRECISE, PILOT.SUCCESSOR, (
            ("ok", ("0",), dict(kind="ok", value=1)),
            ("limit", ("2147483647",), dict(kind="error", reason="Limit")),
        )),
        ("increment or keep", PILOT.PRECISE, PILOT.KEEP, (
            ("increment", ("0",), dict(value=1)), ("keep", ("2147483647",), dict(value=2147483647)),
        )),
    ):
        dest = out / name
        result = build(out, name, dest, source, entry)
        PILOT.require(result.returncode == 0 and not result.stderr
                      and os.fsdecode(result.stdout) == str(dest.resolve() / "pilot.elf") + "\n",
                      f"{name}: sortie de construction")
        report, rows = evidence(dest, source, entry, revision)
        inspections = report["elfInspection"]
        PILOT.require(report["status"] == "built" and set(report["artifacts"]) == {"pilot.c", "pilot.o", "pilot.elf"}
                      and [(row["name"], row["status"]) for row in rows[-5:]] == [(s, 0) for s in STAGES]
                      and inspections["pilot.o"]["type"] == "REL"
                      and inspections["pilot.elf"]["type"] in ("DYN", "EXEC")
                      and inspections["pilot.elf"]["interpreter"] == "/lib64/ld-linux-x86-64.so.2"
                      and b"(NEEDED)" in (dest / inspections["pilot.elf"]["report"]).read_bytes(),
                      f"{name}: inventaire ELF et liaison")
        image = PILOT.pin_image(out, dest / "pilot.elf")
        for case, args, expected in cases:
            PILOT.compare(out, case, source, image, args, 0, expected, entry)

    variant = PILOT.variant(out, "dead-branch", PILOT.BODY, b"  if true then a else b + 1")
    dest = out / "refused"
    report = refusal(out, "refused", dest, variant, PILOT.ROOT, revision, [("pilot-emit", 1)])
    diag = json.loads((dest / "pilot-emit.stderr").read_bytes())
    PILOT.require(diag == dict(tag="PILOT_UNSUPPORTED", owner=PILOT.ROOT, file=variant,
                             line=7, column=25, detail="+ : I32") and not report["artifacts"]
                  and not (dest / "pilot-emit.stdout").read_bytes(), "refus du corps hors fragment")

    real_gcc = shutil.which("gcc")
    PILOT.require(real_gcc, "gcc requis")
    fixture = out / "fixture"
    fixture.mkdir()
    gcc = fixture / "gcc"
    gcc.write_text("#!/bin/sh\n"
                   f'case " $* " in *" -c "*) exec {shlex.quote(real_gcc)}'
                   f' -include {shlex.quote(str(fixture.resolve() / "absent.h"))} "$@";; esac\n'
                   f'exec {shlex.quote(real_gcc)} "$@"\n', encoding="utf-8")
    gcc.chmod(0o700)
    dest = out / "compile-failed"
    env = {**os.environ, "PATH": str(fixture.resolve()) + os.pathsep + os.environ["PATH"]}
    report = refusal(out, "compile-failed", dest, PILOT.SOURCE, PILOT.ROOT, revision,
                     [("pilot-emit", 0), ("pilot-cc", 1)], env)
    PILOT.require(set(report["artifacts"]) == {"pilot.c"}
                  and b"absent.h" in (dest / "pilot-cc.stderr").read_bytes(), "echec GCC sans objet ni ELF")

    dest = out / "maximum"
    before = {path.name: digest(path) for path in dest.iterdir()}
    result = build(out, "already-exists", dest, PILOT.SOURCE, PILOT.ROOT)
    PILOT.require(result.returncode == 1 and not result.stdout and b"already-exists" in result.stderr
                  and before == {path.name: digest(path) for path in dest.iterdir()},
                  "dossier existant inchange")
    nested = Path.cwd() / ("unexpected-3c-output-" + str(os.getpid()))
    result = build(out, "inside-checkout", nested, PILOT.SOURCE, PILOT.ROOT)
    PILOT.require(result.returncode == 1 and not result.stdout and b"inside-checkout" in result.stderr
                  and not nested.exists(), "sortie refusee dans la copie Git")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} NEW_EVIDENCE_DIRECTORY")
    main(Path(sys.argv[1]))
