#!/usr/bin/env bash
# Builds the Lean sources with the official release, checked against its SHA-256 before anything is unpacked.
set -euo pipefail
cd "$(dirname "$0")/.."

# The version is pinned in lean-toolchain. The hash is the one GitHub publishes for
# lean-<version>-linux.tar.zst on https://github.com/leanprover/lean4/releases. Change both together.
sha256=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1

toolchain=$(<lean-toolchain)
version=${toolchain#leanprover/lean4:v}
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Lean checks only run on Linux x86_64.' >&2; exit 1; }

# The folder is named after the hash: another hash never reuses an earlier download.
home="${XDG_CACHE_HOME:-$HOME/.cache}/pendula-lean/$sha256"
if [[ ! -x $home/bin/lake ]]; then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  SECONDS=0
  curl -fsSL --retry 3 -o "$tmp/lean.tar.zst" \
    "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst"
  echo "Lean $version downloaded in ${SECONDS}s"
  echo "$sha256  $tmp/lean.tar.zst" | sha256sum --check --strict
  mkdir "$tmp/lean"
  tar --zstd -xf "$tmp/lean.tar.zst" -C "$tmp/lean" --strip-components=1
  mkdir -p "$(dirname "$home")"
  rm -rf "$home"
  mv "$tmp/lean" "$home"
  echo "Lean $version ready in ${SECONDS}s"
fi

SECONDS=0
"$home/bin/lake" --version
# --wfail: a warning fails the build, so a proof left with `sorry` does not pass.
"$home/bin/lake" build --wfail # The default targets.
"$home/bin/lake" build --wfail Pendula # And every module of the library, imported or not.
echo "Lean build done in ${SECONDS}s"
