# Known traps

One line per trap: what misleads, and what to do instead. A trap that comes back becomes an automatic check.

- Cloud sessions lack `zstd`, which `scripts/lean.sh` needs: install it before `npm run check`.
