#!/usr/bin/env bash
set -euo pipefail
umask 077
export LC_ALL=C
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
fail() { echo "$1" >&2; exit 2; }
[[ $# -ge 2 ]] || fail 'USAGE: pack ARCHIVE | install ARCHIVE SHA256 NEW_DIRECTORY [full|reader]'
archive=$(realpath -m -- "$2")
files=()
reader=()
while read -r group name; do
    [[ $group =~ ^[RF]$ && $name =~ ^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*$ &&
        ! /$name/ =~ /\.\.?/ ]] || fail "MANIFEST: $name"
    files+=("$name")
    if [[ $group == R ]]; then reader+=("$name"); fi
done < "$root/tools/files.txt"
files+=(pendula.sh tools/bundle.sh)
reader+=(pendula.sh)
[[ $(printf '%s\n' "${files[@]}" | sort -fu | wc -l) == ${#files[@]} ]] || fail MANIFEST_DUPLICATE

if [[ $1 == pack && $# == 2 ]]; then
    cd -- "$root"
    for name in "${files[@]}"; do
        [[ -f $name ]] || fail "MISSING: $name"
        part=$name
        while [[ $part == */* ]]; do
            [[ ! -L $part ]] || fail "LINK: $part"
            part=${part%/*}
        done
        [[ ! -L $part ]] || fail "LINK: $part"
    done
    tmp=$(mktemp -- "${archive}.XXXXXXXX")
    trap 'rm -f -- "$tmp"' EXIT
    tar --format=ustar --no-recursion --hard-dereference --mtime=@946684800 \
        --owner=0 --group=0 --numeric-owner --mode=0644 -cf - -- "${files[@]}" | gzip -n > "$tmp"
    ln -T -- "$tmp" "$archive"
    sha256sum < "$archive" | cut -d' ' -f1
    exit 0
fi

[[ $1 == install && ( $# == 4 || $# == 5 ) && $3 =~ ^[0-9a-fA-F]{64}$ ]] ||
    fail 'USAGE: install ARCHIVE SHA256 NEW_DIRECTORY [full|reader]'
case ${5-full} in
    reader) selected=("${reader[@]}") ;;
    full) selected=("${files[@]}") ;;
    *) fail INVALID_ROLE ;;
esac
tmp=$(mktemp)
trap 'rm -f -- "$tmp"' EXIT
cat -- "$archive" > "$tmp"
[[ $(sha256sum < "$tmp" | cut -d' ' -f1) == "${3,,}" ]] || fail ARCHIVE_SHA256
# Only the listed regular files, including their order, may enter a new installation.
tar -tzf "$tmp" | diff -u <(printf '%s\n' "${files[@]}") - || fail ARCHIVE_INVENTORY
tar --numeric-owner -tvzf "$tmp" | awk '$1 !~ /^-/ || $3 > 2097152 {exit 1}' || fail ARCHIVE_ENTRY
mkdir -- "$4"
tar -xzf "$tmp" --no-same-owner --no-same-permissions -C "$4" -- "${selected[@]}"
printf '%s' "${3,,}" > "$4/package.sha256"
unset LC_ALL
bash -- "$4/pendula.sh" setup
