#!/usr/bin/env python3
"""Corpus local 5B. L'argument est un répertoire de résultats neuf."""

import json
import hashlib
import os
from pathlib import Path
import subprocess
import sys


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 tools/test-local-lock-5b.py NEW_DIRECTORY")
    root = Path(sys.argv[1])
    if not root.is_absolute():
        raise SystemExit("absolute result directory required")
    os.umask(0o077)
    root.mkdir(mode=0o700)
    source = root / "sources approuvees"
    source.mkdir(mode=0o700)
    originals = {
        "A.pdl": b"module A; import B; fn f(x: I32) -> I32 requires dom: x < B::N; { x }\r\n",
        "B.pdl": b"module B; import C; const N: I32 = C::Bound;\n",
        "C.pdl": b"module C; const Bound: I32 = 100;\n",
        "Independent.pdl": b"module Independent; fn stable() -> Bool { true }\n",
    }
    for name, data in originals.items():
        (source / name).write_bytes(data)
    records = []

    def run(*args, success):
        cmd = ["lake", "--no-cache", "env", "lean", "-DwarningAsError=true",
               "--run", "tools/LocalLock5B.lean", *map(str, args)]
        result = subprocess.run(cmd, capture_output=True, text=True, check=False)
        records.append({"args": list(map(str, args)), "status": result.returncode,
                        "stdout": result.stdout, "stderr": result.stderr})
        if success:
            assert result.returncode == 0, records[-1]
            assert not result.stderr, records[-1]
            return json.loads(result.stdout)
        assert result.returncode == 2 and not result.stdout, records[-1]
        return result.stderr

    def snapshot(directory):
        return {p.name: p.read_bytes() for p in directory.iterdir()}

    try:
        original_lock_dir = root / "verrou original"
        initial = run("freeze", source, original_lock_dir, success=True)
        lock = original_lock_dir / (initial["snapshot"] + ".pds")
        assert initial["snapshot"] == "27878430437085ae522f538e4236030af022183810653d59ba1b07ca047a63b0"
        assert initial["subject"] == "cb4d2fed47e61a5e0805d0c260373d81afc2b353b5d8fac36b7691def212585c"
        assert hashlib.sha256(lock.read_bytes()).hexdigest() == initial["snapshot"]
        restored = root / "reconstruction neuve"
        result = run("rebuild", source, lock, restored, success=True)
        assert snapshot(restored) == originals
        assert result["snapshot"] == initial["snapshot"]
        assert result["subject"] == initial["subject"]
        assert result["modules"] == initial["modules"]
        assert restored.stat().st_mode & 0o777 == 0o700

        (source / "C.pdl").write_bytes(b"module C; const Bound: I32 = 50;\n")
        altered = snapshot(source)
        refused = root / "refus dependance"
        error = run("rebuild", source, lock, refused, success=False)
        assert "STALE" in error and "modified C.pdl" in error
        assert "invalidated C -> B -> A" in error
        assert not refused.exists() and snapshot(source) == altered

        changed = run("freeze", source, root / "verrou alternatif", success=True)
        old_keys = {m["name"]: m["key"] for m in initial["modules"]}
        new_keys = {m["name"]: m["key"] for m in changed["modules"]}
        assert all(old_keys[n] != new_keys[n] for n in ("A", "B", "C"))
        assert old_keys["Independent"] == new_keys["Independent"]
        assert changed["subject"] != initial["subject"]

        (source / "C.pdl").write_bytes(originals["C.pdl"])
        alternate_lock = root / "verrou alternatif" / (changed["snapshot"] + ".pds")
        error = run("rebuild", source, alternate_lock, root / "refus autre verrou", success=False)
        assert "modified C.pdl" in error and "invalidated C -> B -> A" in error
        (source / "B.pdl").unlink()
        error = run("rebuild", source, lock, root / "refus incomplet", success=False)
        assert "removed B.pdl" in error and "invalidated B -> A" in error
        error = run("freeze", source, root / "refus fermeture incomplete", success=False)
        assert "MISSING_MODULE" in error
        assert not (root / "refus fermeture incomplete").exists()
        (source / "B.pdl").write_bytes(originals["B.pdl"])
        (source / "Extra.pdl").write_bytes(b"module Extra; const N: I32 = 1;\n")
        error = run("rebuild", source, lock, root / "refus ajout", success=False)
        assert "added Extra.pdl" in error
        (source / "Extra.pdl").unlink()
        (source / "notes.txt").write_bytes(b"inventaire incompatible\n")
        error = run("rebuild", source, lock, root / "refus nom", success=False)
        assert "SOURCE_NAME" in error
        (source / "notes.txt").unlink()

        error = run("rebuild", source, lock, source / "sortie", success=False)
        assert "OUTPUT_IN_SOURCES" in error
        existing = root / "deja present"
        existing.mkdir()
        (existing / "sentinelle").write_bytes(b"ne pas ecraser")
        error = run("rebuild", source, lock, existing, success=False)
        assert "DESTINATION_NOT_NEW" in error
        assert snapshot(existing) == {"sentinelle": b"ne pas ecraser"}

        too_long = root / ("x" * (os.pathconf(root, "PC_NAME_MAX") + 1))
        error = run("rebuild", source, lock, too_long, success=False)
        assert "DESTINATION_CREATE" in error and "DESTINATION_NOT_NEW" not in error

        lock_bytes = lock.read_bytes()
        lock.write_bytes(lock_bytes.replace(b"100", b"101"))
        error = run("rebuild", source, lock, root / "refus verrou remplace", success=False)
        assert "SNAPSHOT_ID" in error
        assert not (root / "refus verrou remplace").exists()
        lock.write_bytes(lock_bytes)
        assert snapshot(source) == originals
        print(f"5B OK: {len(records)} operations; evidence={root}")
    finally:
        (root / "observations.json").write_text(
            json.dumps(records, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
