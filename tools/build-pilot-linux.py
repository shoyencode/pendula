"""Build one private Pendula pilot ELF and retain its construction evidence."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
from types import SimpleNamespace


PILOT = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("test-pilot-maximum.py"))))
ARTIFACTS = ("pilot.c", "pilot.o", "pilot.elf")


def command(out, name, args):
    argv = [str(arg) for arg in args]
    env = {**os.environ, "LC_ALL": "C", "GIT_OPTIONAL_LOCKS": "0"}
    executable = shutil.which(argv[0])
    stdout, stderr = out / (name + ".stdout"), out / (name + ".stderr")
    status = None
    failure = None
    with stdout.open("xb") as captured, stderr.open("xb") as diagnostics:
        try:
            status = subprocess.run(argv, stdout=captured, stderr=diagnostics, env=env,
                                    timeout=PILOT.TIMEOUT).returncode
        except subprocess.TimeoutExpired:
            failure = dict(reason="timeout", seconds=PILOT.TIMEOUT)
        except OSError as exc:
            failure = dict(reason="launch-failed", errno=exc.errno)
    PILOT.record_command(out, name, argv, status, executable=executable, failure=failure)
    if failure:
        raise PILOT.BuildError(name, failure["reason"])
    return subprocess.CompletedProcess(argv, status, stdout.read_bytes(), stderr.read_bytes())


def probe(out, name, *argv):
    result = command(out, name, argv)
    if result.returncode != 0:
        raise PILOT.BuildError(name, "command-failed")
    if not result.stdout.strip():
        raise PILOT.BuildError(name, "missing-output")
    return os.fsdecode(result.stdout.rstrip(b"\n"))


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def new_output(path):
    parent = path.parent.resolve(strict=True)
    if any(os.path.lexists(directory / ".git") for directory in (parent, *parent.parents)):
        raise PILOT.BuildError("output", "inside-checkout")
    out = parent / path.name
    out.mkdir(mode=0o700)
    return out


def build(out, source, entry):
    source_path = Path(source)
    host = dict(system=platform.system(), machine=platform.machine(),
                release=platform.release(), distribution=platform.freedesktop_os_release()["PRETTY_NAME"])
    report = dict(formatVersion=1, host=host, cwd=os.getcwd(), entry=entry,
                  source=dict(path=source), python=sys.version, commands="commands.jsonl")
    try:
        probe(out, "git-version", "git", "--version")
        root = probe(out, "git-root", "git", "rev-parse", "--show-toplevel")
        if Path(root).resolve() != Path.cwd():
            raise PILOT.BuildError("git-root", "not-checkout-root")
        report["revision"] = probe(out, "git-revision", "git", "rev-parse", "HEAD")
        probe(out, "git-status", "git", "status", "--porcelain=v1", "--branch")
        if source_path.suffix != ".pdl" or not source_path.is_file():
            raise PILOT.BuildError("source", "expected-pdl-file")
        source_hash = sha256(source_path)
        report["source"]["sha256"] = source_hash

        probe(out, "lake-version", "lake", "--version")
        probe(out, "lean-version", "lake", "--no-cache", "env", "lean", "--version")
        probe(out, "gcc-version", "gcc", "--version")
        linker = probe(out, "gcc-linker", "gcc", "-print-prog-name=ld.bfd")
        probe(out, "ld-bfd-version", linker, "--version")
        probe(out, "readelf-version", "readelf", "--version")
        _, report["elfInspection"] = PILOT.build_elf(out, "pilot", source, entry, run=command)
        if sha256(source_path) != source_hash:
            raise PILOT.BuildError("source", "changed-during-build")
    except PILOT.BuildError as exc:
        report["error"] = dict(stage=exc.stage, reason=exc.reason)
    except OSError as exc:
        report["error"] = dict(stage="filesystem", reason="io-failed", detail=str(exc))

    report["artifacts"] = {}
    try:
        for name in ARTIFACTS:
            try:
                report["artifacts"][name] = dict(sha256=sha256(out / name))
            except FileNotFoundError:
                if "error" not in report:
                    raise
    except OSError as exc:
        report["artifactError"] = str(exc)
        report.setdefault("error", dict(stage="artifacts", reason="io-failed"))

    report["status"] = "refused" if "error" in report else "built"
    with (out / "build.json").open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    if "error" in report:
        error = report["error"]
        raise PILOT.BuildError(error["stage"], error["reason"])
    return out / ARTIFACTS[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--entry", required=True, help="qualified pilot root")
    parser.add_argument("--source", required=True, help="single .pdl input")
    parser.add_argument("--out", required=True, type=Path, help="new directory outside Git")
    args = parser.parse_args()
    try:
        if platform.system() != "Linux" or platform.machine() != "x86_64":
            raise PILOT.BuildError("host", "expected-linux-x86_64")
        if Path.cwd() != Path(__file__).resolve().parents[1]:
            raise PILOT.BuildError("git-root", "not-checkout-root")
        try:
            out = new_output(args.out)
        except FileExistsError as exc:
            raise PILOT.BuildError("output", "already-exists") from exc
        elf = build(out, args.source, args.entry)
    except (PILOT.BuildError, OSError) as exc:
        print(f"3C: {args.entry}: {exc} ({args.out})", file=sys.stderr)
        return 1
    print(elf)
    return 0


if __name__ == "__main__":
    sys.exit(main())
