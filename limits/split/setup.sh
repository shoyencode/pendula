# Source this from the repository root: `copy NAME [apply.py options]` makes and builds a changed copy
# in a new folder under $W. An existing copy is never removed: pick another name.
R="$(pwd)"
W="${W:-/tmp/split}"
export PATH="$(ls -d "$HOME"/.cache/pendula-lean/*/bin | head -1):$PATH"
copy() {
  local name=$1; shift
  mkdir -p "$W" && mkdir "$W/$name" || return 1
  git -C "$R" archive HEAD | tar -x -C "$W/$name"
  python3 -I "$R/limits/split/apply.py" "$W/$name" "$@" || return 1
  (cd "$W/$name" && lake build --wfail pendula Pendula > build.log 2>&1; code=$?; grep -E 'error|axioms|warning' build.log | head -30; exit $code)
}
