# Decisions

One line per choice, newest first: date, choice, reason, how to go back.

- 2026-12-30: removed the web application of the template, since the outline excludes a website; `npm run check` now only runs `scripts/lean.sh`. To go back, revert that pull request.
- 2026-12-30: `npm run check` builds the Lean code with the official Linux archive, checked against its SHA-256 (no elan, no third-party action), because the gate only runs commands. To go back, remove the `scripts/lean.sh` line from `scripts/check.sh`. Measured on the runner (run 52755829527): Lean ready in 17 s, the whole verify job 50 s, under the 10-minute limit; minimal project only.
