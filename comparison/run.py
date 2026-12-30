#!/usr/bin/env python3
"""Runs the official checker and K/2 on the same inputs and lists every difference.

Run from anywhere, after the build (see README.md):
    python3 -I comparison/run.py [--fixed DIR] [--repeat 3] [--only REGEX]
--fixed DIR is a built tree of claude/fix-slow-certificate, used for the long-number cases.
"""
import argparse, json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import gen  # noqa: E402

args = argparse.ArgumentParser()
args.add_argument("--fixed")
args.add_argument("--repeat", type=int, default=3)
args.add_argument("--only", default="")
args.add_argument("--timeout", type=int, default=600)
args.add_argument("--out", default=str(HERE / "results.json"))
A = args.parse_args()

lean = sorted(Path.home().glob(".cache/pendula-lean/*/bin/lake"))
if not lean:
    sys.exit("Lean not found: run bash scripts/lean.sh first")
ENV = dict(os.environ, PATH=f"{lean[0].parent}:{os.environ['PATH']}")
PENDULA = str(ROOT / ".lake/build/bin/pendula")
K2 = str(ROOT / ".lake/build/bin/pendula-k2")
JSON = ["--format", "json", "--verbose"]


def measure(cmd, cwd=ROOT, limit=None):
    """Exit code, seconds, peak memory in MiB and output of one command."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        child = subprocess.Popen(cmd, cwd=cwd, env=ENV, stdout=out, stderr=err, start_new_session=True)
        stopped = []
        def stop():
            stopped.append(True)
            os.killpg(child.pid, signal.SIGKILL)
        timer = threading.Timer(limit or A.timeout, stop)
        timer.start()
        _, status, usage = os.wait4(child.pid, 0)
        timer.cancel()
        seconds = time.monotonic() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0), err.seek(0)
        return {"exit": "TIMEOUT" if stopped else child.returncode, "seconds": round(seconds, 3),
                "mib": round(usage.ru_maxrss / 1024), "stdout": out.read().decode(errors="replace"),
                "stderr": err.read().decode(errors="replace")}


def repeated(cmd, cwd=ROOT):
    runs = [measure(cmd, cwd)]
    for _ in range(A.repeat - 1):
        if runs[0]["seconds"] > 60:
            break
        runs.append(measure(cmd, cwd))
    first = dict(runs[0])
    first["seconds"] = sorted(r["seconds"] for r in runs)[len(runs) // 2]
    first["mib"] = max(r["mib"] for r in runs)
    first["unstable"] = len({(r["exit"], r["stdout"]) for r in runs}) > 1
    return first


def variants(command, paths):
    out = {}
    if command == "verify":
        out["official-interpreted"] = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Verify.lean", *JSON, *paths]
    out["official-compiled"] = [PENDULA, command, *JSON, *paths]
    out["k2-interpreted"] = ["lake", "env", "lean", "--run", "VerifyPendula.lean", command, *paths]
    out["k2-compiled"] = [K2, command, *paths]
    return out


# What differs by design: the list of what is trusted, and each checker's own limits.
def normal(result):
    try:
        data = json.loads(result["stdout"])
    except ValueError:
        return (result["exit"], result["stdout"])
    data.pop("assumptions", None)
    data.pop("budgets", None)
    return (result["exit"], json.dumps(data, sort_keys=True))


def summary(result):
    """Exit code, verdict and message codes of one answer."""
    try:
        data = json.loads(result["stdout"])
    except ValueError:
        return (result["stdout"] + result["stderr"]).strip()[:200]
    found = [f"{d.get('code')} {d.get('kind')}" + (f" {d['reason']}" if d.get("reason") else "")
             + (f" [{d['detail']}]" if d.get("kind") in ("CERT_REJECTED", "K2_PILOT_LIMIT", "IO") else "")
             for d in data.get("diagnostics", [])]
    words = [str(data.get(k)) for k in ("status", "verdict", "classification") if data.get(k)]
    return " ".join(words + sorted(set(found)))[:200]


def compare(case, command, paths, extra=None):
    runs = {name: repeated(cmd) for name, cmd in variants(command, paths).items()}
    base = normal(runs["official-compiled"])
    record = {"case": case, "command": command, "runs": {}}
    record.update(extra or {})
    for name, r in runs.items():
        record["runs"][name] = {"exit": r["exit"], "seconds": r["seconds"], "mib": r["mib"],
                                "answer": summary(r), "same_as_official": normal(r) == base,
                                "unstable": r["unstable"]}
        if normal(r) != base:
            record["runs"][name]["stdout"] = r["stdout"][:6000]
    RESULTS.append(record)
    Path(A.out).write_text(json.dumps(RESULTS, indent=1, ensure_ascii=False) + "\n")
    line = "  ".join(f"{n}={x['exit']}/{x['seconds']}s/{x['mib']}MiB{'' if x['same_as_official'] else ' DIFF'}"
                     for n, x in record["runs"].items())
    print(f"{case} [{command}] {record['runs']['official-compiled']['answer']}\n    {line}", flush=True)
    return record


def sources(work, name, files):
    """A folder that holds only .pdl files, as a snapshot requires."""
    folder = work / "src" / name
    folder.mkdir(parents=True)
    for f in files:
        shutil.copy(f, folder / Path(f).name)
    return folder


def prepare(work, name, folder):
    """Snapshot and certificate. Returns (snapshot, certificate, what prove said)."""
    (work / "snap" / name).mkdir(parents=True)
    taken = measure([PENDULA, "snapshot", str(folder), str(work / "snap" / name)])
    if taken["exit"] != 0:
        return None, None, {"snapshot": (taken["stdout"] + taken["stderr"]).strip()}
    snap = taken["stdout"].strip().splitlines()[0]
    cert = work / f"{name}.pcert"
    proved = measure([PENDULA, "prove", snap, str(cert), str(folder), "--lang", "en"])
    said = {"prove_exit": proved["exit"], "prove_seconds": proved["seconds"], "prove_mib": proved["mib"],
            "prove_message": (proved["stdout"] + proved["stderr"]).strip()[:1500]}
    return snap, cert if cert.exists() else None, said


def stub(work, name, snap):
    """When prove gives no certificate: an empty one, so that both checkers still read the program."""
    text = measure([PENDULA, "rebuild", snap])["stdout"]
    ident = re.search(r"snapshot=(\w+) subject=(\w+)", text)
    profile = Path(snap).read_text()
    form = ("2.3:library:strict:tables" if "front=2E.1" in profile else
            "2.2:library:strict:records" if "front=2A.1" in profile else "2.1:library:strict")
    cert = work / f"{name}.stub.pcert"
    cert.write_text(json.dumps({"format": f"pendula-proof/{form}:axioms=none", "records": [],
                                "snapshot": ident[1], "subject": ident[2]}, separators=(",", ":")))
    return cert


def program(work, name, files, group, keep=None):
    if not re.search(A.only, name):
        return None
    folder = sources(work, name, files)
    snap, cert, said = prepare(work, name, folder)
    if snap is None:
        RESULTS.append({"case": name, "command": "snapshot", "group": group, "runs": {}, **said})
        print(f"{name}: no snapshot: {said['snapshot'][:200]}", flush=True)
        return None
    real = cert is not None
    compare(name, "verify", [snap, str(cert or stub(work, name, snap)), str(folder)],
            {"group": group, "certificate": "from prove" if real else "empty stub", **said})
    return snap, cert, folder


# --- Generated programs for the size ladder ------------------------------------------------

def many_functions(n):
    body = "".join(f"""fn larger{i}(a: I32, b: I32) -> I32
  ensures upper: result >= a and result >= b;
  ensures member: result = a or result = b;
{{
  if a >= b then a else b
}}
""" for i in range(n))
    return "module Many;\n" + body


def many_tiers(n):
    chain = lambda x: " ".join(f"if {x} <= {i * 100} then {i} else" for i in range(1, n + 1)) + f" {n + 1}"
    return f"""module Tiers;
fn tier(x: I32) -> I32
  ensures table: result = ({chain('x')});
{{
  {chain('x')}
}}
"""


def many_flags(n):
    names = [f"f{i}" for i in range(n)]
    params = ", ".join(f"{x}: Bool" for x in names)
    every = " and ".join(names)
    chain = " ".join(f"if not {x} then false else" for x in names[:-1]) + " " + names[-1]
    return f"""module Flags;
fn accept({params}) -> Bool
  ensures all: result = ({every});
{{
  {chain}
}}
"""


def many_clauses(n):
    clauses = "".join(f"  ensures c{i}: x = {i} implies result = x;\n" for i in range(n))
    return f"module Clauses;\nfn same(x: I32) -> I32\n  ensures base: result = x;\n{clauses}{{\n  x\n}}\n"


def long_numbers(work, snap, cert, folder):
    """Damaged certificates that hold long numbers, with and without the fix of the official checker."""
    good = json.loads(cert.read_text())
    cases = {"exponents-1": ["1e100000"], "exponents-5": ["1e100000"] * 5, "exponents-40": ["1e100000"] * 40,
             "digits-400000": ["9" * 400000], "digits-21": ["1" * 21]}
    for label, numbers in cases.items():
        record = {"ambiguous": "unknown", "domain": {"witness": {"values": ["@"]}}, "name": good["records"][0]["name"],
                  "undefinedPost": "unknown", "violation": "unknown"}
        text = json.dumps(dict(good, records=[record]), separators=(",", ":"), sort_keys=True)
        bad = work / f"{label}.pcert"
        bad.write_text(text.replace('"@"', ",".join(numbers)))
        paths = [snap, str(bad), str(folder)]
        result = compare(f"long-{label}", "verify", paths, {"group": "long numbers"})
        if A.fixed:
            tree = Path(A.fixed).resolve()
            for name, cmd in {"official-fixed-interpreted": ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Verify.lean", *JSON, *paths],
                              "official-fixed-compiled": [str(tree / ".lake/build/bin/pendula"), "verify", *JSON, *paths]}.items():
                r = repeated(cmd, tree)
                result["runs"][name] = {"exit": r["exit"], "seconds": r["seconds"], "mib": r["mib"],
                                        "answer": summary(r), "same_as_official": None, "unstable": r["unstable"]}
                print(f"    {name}={r['exit']}/{r['seconds']}s/{r['mib']}MiB {summary(r)}")
            Path(A.out).write_text(json.dumps(RESULTS, indent=1, ensure_ascii=False) + "\n")


def table(results, path):
    """One line per case: the official answer, then time and memory of each way to run."""
    names = ["official-interpreted", "official-compiled", "k2-interpreted", "k2-compiled",
             "official-fixed-interpreted", "official-fixed-compiled"]
    lines = ["# Results", "", "Exit code, median seconds and peak MiB. `*` marks an answer that differs from the",
             "compiled official checker's. Full data: `results.json`.", "",
             "| Case | Command | Official answer (compiled) | off. int. | off. comp. | K/2 int. | K/2 comp. | fixed int. | fixed comp. |",
             "|---|---|---|---|---|---|---|---|---|"]
    for c in results:
        runs = c["runs"]
        if not runs:
            continue
        cells = [f"{r['exit']} / {r['seconds']:.2f} / {r['mib']}" + (" \\*" if r["same_as_official"] is False else "")
                 if (r := runs.get(n)) else "" for n in names]
        lines.append(f"| `{c['case']}` | {c['command']} | {runs['official-compiled']['answer'].replace('|', '/')} | "
                     + " | ".join(cells) + " |")
    lines += ["", "## Answers that differ", ""]
    for c in results:
        for n, r in c["runs"].items():
            if r["same_as_official"] is False:
                lines.append(f"- `{c['case']}`, {n}: exit {r['exit']}, {r['answer']}")
    Path(path).write_text("\n".join(lines) + "\n")


RESULTS = []
with tempfile.TemporaryDirectory(prefix="pendula-compare-") as tmp:
    work = Path(tmp)
    made = {}
    for name in gen.P:
        made[name] = program(work, name, sorted((HERE / "programs" / name).glob("*.pdl")), "written for this comparison")

    # Changes to a program: diff takes two snapshots.
    for name, (base, _, _) in gen.D.items():
        if not re.search(A.only, name):
            continue
        old = made.get(base) or program(work, base, sorted((HERE / "programs" / base).glob("*.pdl")), "written for this comparison")
        folder = sources(work, name, sorted((HERE / "programs" / name).glob("*.pdl")))
        (work / "snap" / name).mkdir(parents=True)
        new = measure([PENDULA, "snapshot", str(folder), str(work / "snap" / name)])["stdout"].strip()
        compare(name, "diff", [old[0], new], {"group": "changes", "baseline": base})
        compare(f"{name}-mutation", "mutations", [old[0], str(folder)], {"group": "changes", "baseline": base})

    # The examples that the repository already holds.
    pdl = lambda d, *names: [ROOT / d / n for n in names] if names else sorted((ROOT / d).glob("*.pdl"))
    examples = {
        "ex-demo": pdl("examples", "Demo.pdl"),
        "ex-stock": pdl("examples", "Policy.pdl", "Stock.pdl"),
        "ex-noyau-all": pdl("examples-noyau"),
        "ex-noyau-decision": pdl("examples-noyau", "Decision.pdl"),
        "ex-noyau-opcodes": pdl("examples-noyau", "Opcodes.pdl"),
        "ex-noyau-naturals": pdl("examples-noyau", "Naturels.pdl"),
        "ex-noyau-blocks": pdl("examples-noyau", "Blocs.pdl"),
        "ex-precise": pdl("examples-precise"),
        "ex-records": pdl("examples-records"),
        "ex-tables": pdl("examples-tables"),
        "ex-transitions": pdl("examples-transitions"),
    }
    for name, files in examples.items():
        made[name] = program(work, name, files, "existing examples")
    if made.get("ex-demo"):
        snap, _, folder = made["ex-demo"]
        compare("ex-certificates-maximum", "verify", [snap, str(ROOT / "certificates/maximum.pcert"), str(folder)],
                {"group": "existing examples"})

    # Sizes.
    ladder = [(f"size-functions-{n}", "Many", many_functions(n)) for n in (50, 200, 250, 1200, 1400)]
    ladder += [(f"size-tiers-{n}", "Tiers", many_tiers(n)) for n in (8, 16, 24, 48, 64)]
    ladder += [(f"size-clauses-{n}", "Clauses", many_clauses(n)) for n in (1, 2, 3, 4, 5, 6)]
    ladder += [(f"size-flags-{n}", "Flags", many_flags(n)) for n in (4, 7, 8, 9)]
    for name, module, text in ladder:
        if re.search(A.only, name):
            path = work / f"{name}-text" / f"{module}.pdl"
            path.parent.mkdir()
            path.write_text(text)
            program(work, name, [path], "sizes")

    if made.get("p02_loyalty_discount") and made["p02_loyalty_discount"][1]:
        long_numbers(work, *made["p02_loyalty_discount"])
table(RESULTS, str(Path(A.out).with_suffix(".md")))
