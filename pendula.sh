#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
if [[ -n ${PENDULA_LEAN_HOME:-} ]]; then
    bin=$PENDULA_LEAN_HOME/bin
else
    lean=$(type -P lean || true)
    bin=${lean%/*}
fi
if [[ -z $bin || ! -x $bin/lean || ! -x $bin/lake || ! -f $bin/../lib/lean/Init.olean ]]; then
    echo 'P1204: PENDULA_LEAN_HOME doit designer la distribution Linux de Lean 4.37.1.' >&2
    exit 2
fi
bin=$(cd -- "$bin" && pwd -P)
export PATH="$bin:$PATH"
unset LEAN_PATH LEAN_SYSROOT
version=$("$bin/lean" --version)
if [[ $version != 'Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)' ]]; then
    echo "TOOLCHAIN_MISMATCH: $version" >&2
    exit 2
fi
if [[ ${1:-} == setup && $# == 1 ]]; then
    target=+Pendula.Command
    if [[ -f Main.lean ]]; then target=pendula; fi
    "$bin/lake" --no-cache --rehash -q build "$target"
    set -- doctor
fi
case ${1:-} in
    doctor|verify)
        entry=Verify.lean
        if [[ $1 == doctor ]]; then entry=tools/Doctor.lean; fi
        shift
        exec "$bin/lake" --no-cache env "$bin/lean" -DwarningAsError=true --run "$entry" "$@" ;;
esac
if [[ ! -f Main.lean ]]; then echo 'READER_ONLY: doctor | verify' >&2; exit 2; fi
if [[ ! -x .lake/build/bin/pendula ]]; then echo 'Lancer bash pendula.sh setup.' >&2; exit 2; fi
exec .lake/build/bin/pendula "$@"
