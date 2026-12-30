"""3D regressions for the real Linux ELF and source token locations."""

import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
from types import SimpleNamespace


pilot = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("test-pilot-maximum.py"))))


def write_failure(out, name, image, inputs, sink, target, restore_signals=True):
    args = [str(image.path), *inputs]
    observed_sha256 = pilot.image_digest(image.path)
    pilot.require(observed_sha256 == image.sha256, f"{name}: image différente de la construction")
    result = subprocess.run(args, stdout=sink, stderr=subprocess.PIPE, timeout=pilot.TIMEOUT,
                            env={**os.environ, "LC_ALL": "C"}, restore_signals=restore_signals)
    stderr = name + ".stderr"
    (out / stderr).write_bytes(result.stderr)
    pilot.append_log(out, "transport.jsonl", name=name, entry=pilot.ROOT, cwd=os.getcwd(),
                     argv=args, status=result.returncode, expected_status=2,
                     expected_sha256=image.sha256, observed_sha256=observed_sha256,
                     stdout_target=target, stderr=stderr, restore_signals=restore_signals)
    pilot.require(result.returncode == 2 and result.stderr,
                  f"{name}: échec stdout attendu au statut 2, observé {result.returncode} "
                  "(voir transport.jsonl et stderr)")
    print(f"{name}: status={result.returncode}, stdout={target}")


def output_failures(out):
    image = pilot.build(out, "runtime-demo", pilot.SOURCE)
    pilot.require(signal.getsignal(signal.SIGPIPE) == signal.SIG_IGN,
                  "Python doit ignorer SIGPIPE pour le cas hérité")
    for mode, restore in (("default", True), ("inherited", False)):
        read_fd, write_fd = os.pipe()
        os.close(read_fd)
        with os.fdopen(write_fd, "wb") as sink:
            write_failure(out, f"closed-pipe-{mode}", image, ("2", "3"), sink,
                          "pipe-without-reader", restore_signals=restore)
    for name, inputs in (("full-value", ("2", "3")), ("full-diagnostic", ("2",))):
        with open("/dev/full", "wb") as sink:
            write_failure(out, name, image, inputs, sink, "/dev/full")


def locations(out):
    text = Path(pilot.PRECISE).read_bytes().replace(b"\r\n", b"\n")
    for old, new in (
        (b"  ensures atLimit: n = 2147483647 implies result = error",
         b"  requires positive: n >= 1;\n"
         b"  ensures atLimit: n = 2147483647 implies result = error"),
        (pilot.SUCCESSOR_BODY, b"  ok(n)"),
        (b"  ensures monotone: result >= n;",
         b"  requires nonNegative: n >= 0;\n  ensures monotone: result >= n;"),
    ):
        pilot.require(text.count(old) == 1, f"{pilot.PRECISE}: point de mutation absent ou ambigu")
        text = text.replace(old, new)
    logical_source = out / "sites.pdl"
    for mode, newline in (("lf", b"\n"), ("crlf", b"\r\n")):
        contents = text.replace(b"\n", newline)
        snapshot = out / f"sites-{mode}.pdl"
        snapshot.write_bytes(contents)
        logical_source.write_bytes(contents)
        source = str(logical_source)
        pilot.append_log(out, "sources.jsonl", newline=mode, source=source,
                         snapshot=str(snapshot), sha256=pilot.image_digest(logical_source))
        image = pilot.build(out, f"sites-{mode}", source, pilot.KEEP)
        for arg, tag, owner, clause, line, column in (
            ("-1", "PRECONDITION", pilot.KEEP, "nonNegative", 12, 12),
            ("0", "PRECONDITION", pilot.SUCCESSOR, "positive", 17, 8),
            ("1", "POSTCONDITION", pilot.SUCCESSOR, "next", 6, 11),
            ("2147483647", "POSTCONDITION", pilot.SUCCESSOR, "atLimit", 5, 11),
        ):
            pilot.compare(out, f"{mode}-{clause}", source, image, (arg,), 1,
                          dict(tag=tag, owner=owner, clause=clause,
                               file=source, line=line, column=column), pilot.KEEP)


def main(out):
    pilot.require_host()
    out.mkdir(mode=0o700)
    output_failures(out)
    locations(out)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} NEW_EVIDENCE_DIRECTORY")
    main(Path(sys.argv[1]))
