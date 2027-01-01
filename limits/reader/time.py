"""Runs `prove` then `Verify.lean` on one program and prints time, peak memory and verdicts."""
import json, os, subprocess, sys, time

label, copy, snap, source, cert = sys.argv[1:]


def run(args):
    start = time.time()
    p = subprocess.Popen(args, cwd=copy, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.read().decode(errors="replace")
    _, status, usage = os.wait4(p.pid, 0)
    return os.waitstatus_to_exitcode(status), out, time.time() - start, usage.ru_maxrss / 1e6


def brief(out):
    lines = [x for x in out.splitlines() if x.strip()]
    return " | ".join(x for x in lines if x.startswith("READ")) + "  " + " / ".join(
        x for x in lines if not x.startswith("READ"))[:600]


code, out, seconds, peak = run([".lake/build/bin/pendula", "prove", snap, cert, source, "--lang", "en"])
size = os.path.getsize(cert) if os.path.exists(cert) else 0
print(f"{label}: prove exit {code} {seconds:.1f}s {peak:.1f}GB cert {size}B\n    {brief(out)}", flush=True)
if size:
    code, out, seconds, peak = run(["lake", "env", "lean", "--run", "Verify.lean", snap, cert, source])
    print(f"{label}: verify exit {code} {seconds:.1f}s {peak:.1f}GB\n    {brief(out)}", flush=True)
