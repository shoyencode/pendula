"""Measures a changed copy (see apply.py). Run from anywhere, with Lean's bin folder on PATH.

    python3 -I limits/split/measure.py COPY nine|pairs|files [--runs N]

One JSON line per case. Peak memory is the resident maximum that /usr/bin/time reports."""
import argparse, json, pathlib, re, statistics, subprocess, tempfile

p = argparse.ArgumentParser()
p.add_argument("copy", type=pathlib.Path)
p.add_argument("what", choices=["nine", "pairs", "files"])
p.add_argument("--runs", type=int, default=3)
p.add_argument("--only", default="")
p.add_argument("--timeout", type=int, default=600)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
programs = here.parent / "programs"
binary = a.copy.resolve() / ".lake/build/bin/pendula"
tmp = pathlib.Path(tempfile.mkdtemp(prefix="split-measure-"))
count = 0


def fresh(suffix=""):
    global count
    count += 1
    return tmp / f"f{count}{suffix}"


def run(cmd):
    stats = fresh()
    try:
        r = subprocess.run(["/usr/bin/time", "-o", str(stats), "-f", "%e %M", "timeout", str(a.timeout)] + [str(x) for x in cmd],
                           cwd=a.copy, capture_output=True, text=True)
    finally:
        pass
    seconds, kib = stats.read_text().split()[-2:]
    return {"exit": r.returncode, "s": float(seconds), "MiB": int(kib) // 1024, "out": r.stdout, "err": r.stderr}


def answer(r):
    try:
        j = json.loads(r["out"])
    except ValueError:
        return {"text": (r["out"] + r["err"]).strip().splitlines()[-3:]}
    goals = {f["name"]: {o["id"]: o["status"] for o in f.get("obligations", [])} for f in j.get("functions", [])}
    found = [{"tag": d.get("code"), "obligation": d.get("obligation"), "counterexample": d.get("counterexample"),
              "reason": d.get("detail")} for d in j.get("diagnostics", [])]
    return {"verdict": j.get("verdict"), "goals": goals, "diagnostics": found,
            "classes": {f["name"]: f.get("classification") for f in j.get("functions", []) if f.get("classification")}}


def snapshot(folder):
    out = fresh()
    out.mkdir()
    r = subprocess.run([str(binary), "snapshot", str(folder), str(out)], capture_output=True, text=True, check=True)
    return r.stdout.strip()


def med(runs):
    return {"s": statistics.median(r["s"] for r in runs), "MiB": statistics.median(r["MiB"] for r in runs),
            "runs": len(runs), "s_all": [r["s"] for r in runs]}


def check(name, folder, runs):
    snap = snapshot(folder)
    proved, verified = [], []
    for _ in range(runs):
        cert = fresh(".pcert")
        proved.append(run([binary, "prove", snap, cert, folder, "--lang", "en", "--format", "json"]))
        if not cert.exists():
            break
        verified.append(run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "Verify.lean", snap, cert, folder,
                             "--lang", "en", "--format", "json"]))
    row = {"case": name, "prove_exit": proved[-1]["exit"], "prove": med(proved),
           "sizes": sorted(set(l for l in proved[-1]["err"].splitlines() if l.startswith("SIZE"))),
           "searches": [l for l in proved[-1]["err"].splitlines() if l.startswith("SEARCH")]}
    if verified:
        text = cert.read_text()
        row.update({"verify_exit": verified[-1]["exit"], "verify": med(verified), "bytes": len(text.encode()),
                    "nodes": {rec["name"]: {k: len(v["split"]["shape"]) for k, v in rec.items()
                                            if isinstance(v, dict) and "split" in v} for rec in json.loads(text)["records"]},
                    "answer": answer(verified[-1])})
    else:
        row["answer"] = answer(proved[-1])
    return row


def emit(row):
    print(json.dumps(row), flush=True)


NINE = ["p01_shipping_fee", "p04_ticket_category", "p05_loan_boundary", "p09_rate_limiter", "p12_fee_monotonic",
        "p13_seat_table", "p15_order_states", "p16_approval_flow", "p19_cart_extras"]

if a.what == "nine":
    for name in NINE:
        if re.search(a.only, name):
            emit(check(name, programs / name, a.runs))
elif a.what == "pairs":
    base_of = {"d1_same_behaviour": "p01_shipping_fee", "d2_broken_boundary": "p04_ticket_category",
               "d3_weakened_contract": "p09_rate_limiter", "d4_changed_price": "p04_ticket_category",
               "e1_same_behaviour": "p01b_shipping_fee", "e2_broken_boundary": "p04b_ticket_category",
               "e3_weakened_contract": "p10_withdrawal_overflow", "e4_changed_price": "p14_stock_transfer",
               "p01_shipping_fee": "p01_shipping_fee", "p13_seat_table": "p13_seat_table",
               "p16_approval_flow": "p16_approval_flow"}
    folder = lambda n: here / "pairs" / n if (here / "pairs" / n).is_dir() else programs / n
    for new, old in base_of.items():
        if not re.search(a.only, new):
            continue
        before, after = snapshot(folder(old)), snapshot(folder(new))
        for command, target in [("diff", after), ("mutations", folder(new))]:
            runs = [run([binary, command, before, target, "--lang", "en", "--format", "json"]) for _ in range(a.runs)]
            emit({"case": f"{new} against {old}", "command": command, "exit": runs[-1]["exit"], "time": med(runs),
                  "goals": [l for l in runs[-1]["err"].splitlines() if l.startswith("GOAL")],
                  "answer": answer(runs[-1])})
else:
    # One file with N copies of a function: how many one `verify` accepts.
    for name, file, function in [("p13_seat_table", "Seats", "book"), ("p16_approval_flow", "Review", "approve")]:
        if not re.search(a.only, name):
            continue
        source = (programs / name / f"{file}.pdl").read_text()
        start = source.index(f"fn {function}(")
        head, body = source[:start], source[start:]

        def library(n):
            d = fresh()
            d.mkdir()
            (d / f"{file}.pdl").write_text(head + "\n".join(body.replace(f"fn {function}(", f"fn {function}{i}(") for i in range(n)))
            return d

        for n in [1, 2, 3, 4, 6, 8, 12, 13, 16, 24]:
            row = check(f"{name} x{n}", library(n), 1)
            emit({k: row.get(k) for k in ["case", "prove_exit", "prove", "verify_exit", "verify", "bytes"]}
                 | {"verdict": row["answer"].get("verdict"), "tail": row["answer"].get("text") or
                    sorted(set(str(d["tag"]) for d in row["answer"].get("diagnostics", [])))})
            if row.get("verify_exit") != 0:
                break
