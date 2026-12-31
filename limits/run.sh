#!/usr/bin/env bash
# Measures which limit each program hits and what two candidate changes would do.
# Run from anywhere: bash limits/run.sh [raised-too]
# Nothing in the repository is changed: the changes are applied to copies in a temporary folder.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$here")"
work="$(mktemp -d)"
bash "$root/scripts/lean.sh" >/dev/null || exit 1
PATH="$(dirname "$(ls -d "$HOME"/.cache/pendula-lean/*/bin/lake | head -1)"):$PATH"
(cd "$root" && lake build pendula >/dev/null) || exit 1
pendula="$root/.lake/build/bin/pendula"

mkdir -p "$work/src"
cp -r "$here/programs/." "$work/src/"
python3 -I "$here/ladder.py" "$work/src"
for dir in "$work"/src/*/; do
  name="$(basename "$dir")"
  mkdir -p "$work/snap/$name"
  "$pendula" snapshot "$dir" "$work/snap/$name" >/dev/null || echo "no snapshot: $name"
done

echo "## Unchanged checker"
for dir in "$work"/src/*/; do
  name="$(basename "$dir")"
  snap="$(ls -d "$work/snap/$name"/* | head -1)"
  echo "== $name"
  timeout 60 "$pendula" prove "$snap" "$work/$name.pcert" "$dir" --lang en 2>&1 | head -4
done

# raised: every limit much higher. join: the same, plus booleans merged while the program is read.
for kind in raised join; do
  copy="$work/$kind"
  cp -r "$root" "$copy"
  rm -rf "$copy/.git"
  python3 -I "$here/variant.py" "$copy" "$kind" || exit 1
  cp "$here/Tree.lean" "$copy/Pendula/Proof/Tree.lean"
  cp "$here/probe.lean" "$here/tree.lean" "$copy/"
  (cd "$copy" && lake build pendula Pendula.Proof.Tree) | grep -E '^error|axioms' || true
  for dir in "$work"/src/*/; do
    name="$(basename "$dir")"
    snap="$(ls -d "$work/snap/$name"/* | head -1)"
    echo "== $kind $name: sizes"
    (cd "$copy" && timeout 120 lake env lean --run probe.lean "$snap" 2>&1 | head -30)
    echo "== $kind $name: split certificates"
    (cd "$copy" && timeout 45 lake env lean --run tree.lean "$snap" 2>&1 | grep -v '^STEPS' | head -12)
    pkill -f "tree.lean $snap" 2>/dev/null
    if [ "${1:-}" = raised-too ]; then
      echo "== $kind $name: current certificates, limits raised"
      (cd "$copy" && timeout 60 .lake/build/bin/pendula prove "$snap" "$work/$kind-$name.pcert" "$work/src/$name" --lang en 2>&1 | grep -v '^STEPS' | head -6; echo "exit ${PIPESTATUS[0]}")
    fi
  done
done
rm -rf "$work"
