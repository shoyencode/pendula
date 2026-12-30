# Decisions

One line per choice, newest first: date, choice, reason, how to go back.

- 2026-12-30: `npm run check` builds the Lean code with the official Linux archive, checked against its SHA-256 (no elan, no third-party action), because the gate only runs commands. The Lean step runs after the acceptance tests, since building Lean code can run any command. To go back, remove the `scripts/lean.sh` line from `scripts/check.sh`. Measured on the runner (run 52755829527): Lean ready in 17 s, the whole verify job 50 s, under the 10-minute limit; minimal project only.
- Start: React and Vite for the interface, Cloudflare Workers for the API and the hosting, all free. To change host, only `cloudflare.config.ts`, `worker/index.ts` and `worker/data/` need rewriting.
