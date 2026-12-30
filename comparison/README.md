# Comparing the two checkers

Runs `Verify.lean` (official) and K/2 on the same snapshots and certificates, interpreted and compiled,
and compares answer, message, exit code, time and peak memory.

From the project folder, on Linux x86_64 with `zstd`:

```
bash scripts/lean.sh
lake="$HOME/.cache/pendula-lean/$(sed -n 's/^sha256=//p' scripts/lean.sh)/bin/lake"
"$lake" build --wfail pendula pendula-k2 +VerifyPendula
python3 -I comparison/run.py
```

For the long-number cases with the corrected official checker, build `claude/fix-slow-certificate`
(56536cf) in another folder with `bash scripts/lean.sh` and add `--fixed THAT_FOLDER`.
A full run took about 45 minutes on 4 virtual CPUs; most of it is the size ladder.

| File | Content |
|---|---|
| `INTENT.md` | What each program is meant to show, written before running it |
| `programs/` | The programs, one folder each. `gen.py` holds the same text and the edits of the `diff` pairs; the script reads `gen.py` |
| `run.py` | The comparison |
| `results.md`, `results.json` | The recorded run |

Two answers are "the same" when exit code and JSON output are equal once `assumptions` and `budgets`,
which differ by design, are removed.

The recorded `results.json` joins three runs of the script on one machine (everything, then the second
drafts, then the long-number certificates on a program that has a certificate).
