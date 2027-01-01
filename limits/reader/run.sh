#!/usr/bin/env bash
# Issue 69: measures the prototype reading on the cart and on 12 `implies` clauses.
# `bash limits/reader/run.sh measure` or `... difftest`. Nothing in the repository is changed.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="${STUDY_WORK:-$(mktemp -d)}"
bash "$root/scripts/lean.sh" >/dev/null || exit 1
PATH="$(dirname "$(ls -d "$HOME"/.cache/pendula-lean/*/bin/lake | head -1)"):$PATH"
(cd "$root" && lake build pendula >/dev/null) || exit 1

snapshot() { # program folder, output folder
  mkdir -p "$2" && "$root/.lake/build/bin/pendula" snapshot "$1" "$2" >/dev/null && ls "$2"/*.pds | head -1
}

difftest() {
  copy="$work/diff"; rm -rf "$copy"; mkdir -p "$copy"
  (cd "$root" && tar cf - --exclude=.git --exclude=node_modules .) | (cd "$copy" && tar xf -)
  python3 -I "$here/variant.py" module "$copy" || exit 1
  cp "$here/Difftest.lean" "$copy/"
  printf '\n[[lean_lib]]\nname = "Study"\n\n[[lean_exe]]\nname = "difftest"\nroot = "Difftest"\n' >>"$copy/lakefile.toml"
  (cd "$copy" && lake build difftest >/dev/null) || exit 1
  bin="$copy/.lake/build/bin/difftest"
  for seed in 1 2 3; do
    python3 -I "$here/gen.py" "$work/src$seed" 500 "$seed"
    for d in "$work/src$seed"/*/; do snapshot "$d" "$work/snap$seed/$(basename "$d")" >/dev/null; done
    for mode in join named; do
      echo "== seed $seed"
      "$bin" "$mode" 200 "$work/snap$seed"/*/*.pds | tail -8 | cut -c1-600
    done
  done
  echo "== the programs of the repository"
  i=0
  for d in "$root"/examples*/ "$root"/examples*/*/ "$here"/programs/*/; do
    ls "$d"*.pdl >/dev/null 2>&1 || continue
    i=$((i + 1)); snapshot "$d" "$work/repo/$i" >/dev/null 2>&1
  done
  for mode in join named; do
    "$bin" "$mode" 2000 "$work"/repo/*/*.pds | tail -8 | cut -c1-600
  done
  echo "== planted bugs, each must give differences"
  (cd "$copy" && python3 -I "$here/mutate.py" "$work")
}

measure() {
  for mode in ${MODES:-base join named nums}; do
    copy="$work/$mode"; rm -rf "$copy"; mkdir -p "$copy"
    (cd "$root" && tar cf - --exclude=.git --exclude=node_modules .) | (cd "$copy" && tar xf -)
    if [ "$mode" != base ]; then python3 -I "$here/variant.py" copy "$copy" "$mode" || exit 1; fi
    (cd "$copy" && lake build pendula >/dev/null) || { echo "$mode: build failed"; continue; }
    for d in "$here"/programs/*/ "$root"/examples-realistic/*/; do
      name="$(basename "$d")"
      snap="$(snapshot "$d" "$work/snap/$mode-$name" 2>/dev/null)" || continue
      rm -f "$work/$mode-$name.pcert"
      python3 -I "$here/time.py" "$mode $name" "$copy" "$snap" "$d" "$work/$mode-$name.pcert"
    done
  done
}

"${1:-measure}"
