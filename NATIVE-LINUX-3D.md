# 3D — Outputs and sites of the Linux pilot

Report of the internal counter-review of 24 December 2026.
The Git history and the pieces of the campaign are not included
in the transfer copy.

## Launcher boundary

The private format of [3A](NATIVE-LINUX.md) does not change: status **0** for
a value or a business refusal `error(Limit)` without payload, **1** for a
handled diagnostic. These two statuses assume that the launcher wrote and
flushed stdout without error. At startup, the launcher ignores `SIGPIPE` in
its own process only: a pipe without a reader makes `EPIPE` come back up to
`puts`, `printf` or `fflush`, whatever the inherited disposition.
As for `/dev/full` (`ENOSPC`), the launcher attempts to write
`pilot: stdout` on stderr and returns **2**, without an exploitable observation.
If setting up the disposition fails, it attempts `pilot: SIGPIPE`
on stderr and also returns **2**. The delivery of stderr is not
guaranteed and possible partial bytes of stdout do not count as a result.

V6 classes a normal return **2** as `incompatible-status` before
interpreting the bytes. It continues to distinguish a process terminated
by a signal (`signal`), an output without LF (`truncated-output`), an
incomplete collection (`collection-failed`) and a startup failure
(`launch-failed`, `errno` available, without deducing a loader cause).
The new V6 case simulates an `EIO` when reading the attributes of stderr:
the test ELF ended at **0**, with a complete JSON on stdout, but
no observation is admitted.

## Replay and results

Ubuntu x86-64 under WSL 2, with GCC, binutils, glibc and Python 3.
Pre-existing toolchain: Lean 4.37.1
(`6be762c4573d467cf3159beda61a8e74cc269a36`), Lake
`5.0.0-src+6be762c`.
Clean copies extracted from `git archive --format=tar` on the Linux file
system, without transferred Lake objects. From the candidate copy:

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
export LC_ALL=C
lake --no-cache --rehash build Pendula
python3 tools/test-pilot-maximum.py pilot-evidence
python3 tools/test-pilot-observation.py observation-evidence
python3 tools/test-pilot-runtime.py runtime-evidence
for test in TestCompiler TestDiagnostics TestProof TestRecords TestTableScaffold TestTables TestTransitions; do
  lake --no-cache env lean -DwarningAsError=true --run "$test.lean"
done
```

The eleven commands returned **0**, empty stderr. The existing corpus
keeps its **31 expected values**: 15 values and 1 business refusal at status 0,
12 diagnostics at status 1 concordant between K/2 and ELF, and 3 emission
refusals at status 1. The **29 original V6 trials** are unchanged:
4 observations admitted, 20 rejections of output/format/status, one signal
(`−15`), one timeout (child reaped at `−9`) and 3 non-launches.
Delta: **1** simulated `collection-failed` in V6, **4** write failures
of the real ELF and **8** site comparisons.

On the benign ELF `Demo::maximum(2, 3)` of the mandate, the pipe without a reader
gave `−13` (`SIGPIPE`) with the default disposition and **2** if
inherited ignored; `/dev/full` already gave **2**. On the candidate, the
two modes of the pipe and the redirections to `/dev/full` of a value
`maximum(2, 3)` and of a diagnostic `ARITY` (`maximum` launched with `2`
alone) all give **2**, with `pilot: stdout` on stderr. The trials
redirect stdout to the real channel, not to an ordinary capture.

The ELF of `Precise::incrementOrKeep` was rebuilt twice from the
same logical path `runtime-evidence/sites.pdl`, once in LF and
once in CRLF, without any other difference of bytes. For each input and
each version, the ELF, `UnitK.run` and the literal expected value agree on
status **1** and the fields `tag`, `owner`, `clause`, `file`, `line`
and `column`:

| Input | Diagnostic and owner | Clause | Site of the token |
|---|---|---|---|
| `-1` | `PRECONDITION`, `Precise::incrementOrKeep` | `nonNegative` | 12:12, label of the first fault |
| `0` | `PRECONDITION`, `Precise::successor` | `positive` | 17:8, call in `case successor(n)` |
| `1` | `POSTCONDITION`, `Precise::successor` | `next` | 6:11, clause label |
| `2147483647` | `POSTCONDITION`, `Precise::successor` | `atLimit` | 5:11, clause label |

## Local pieces and limits

Paths relative to the root of the campaign:

| Piece | SHA-256 |
|---|---|
| `candidate.tar` | `b08c9e0fce6612ba4f69a00161304ea65bf2d0b1db79aff78daa27e9ae0bd6dd` |
| `evidence/SHA256SUMS` (440 entries rechecked) | `6e75965a38f79cc677e445a417e3a8e4c9a1223876071520ef175ac6ceecaa70` |
| `candidate/runtime-evidence/sites-lf.pdl` | `9fc8910f7e5d4b3e79b9014e2e24c9970c99f5fa60fdb06a0ac6d10de3e798c5` |
| `candidate/runtime-evidence/sites-crlf.pdl` | `097231b7196d5b99e264a9295138dd7b322709b5fd3389c8383d510787912d92` |
| `candidate/runtime-evidence/runtime-demo.elf` | `6feed5ee6e77a80dc936a00dfdf88cc3dcaa1148dcd75f2b6222c39d16b5ef1d` |

`evidence/commands.tsv` and `host.txt` record commands, statuses and
host. Under `candidate/`, the three `*-evidence` folders keep the
JSONL logs and the available raw streams; `runtime-evidence` keeps
the two sources, their identities (`sources.jsonl`) and the redirections
outside capture (`transport.jsonl`). The probe is recorded in
`probes.stdout` (SHA-256
`73a5e1be584a330cc58c44737a1f164f5c76852f04f89b9c9829746f09e5f735`).

No debug map: the positions come from the K/2 tokens of the
source at emission, not from the ELF or from reading a current file again.
The hashes attest neither the loaded image nor its dependencies.
Short writes and the real absence of a dependency were not
exercised. No trial outside Linux, network, installation, elevation or
change of protections. The K/2 regressions are neither a new
proof of the witnesses, nor an OpenSSH check of the references, nor a machine
proof. No J3 conclusion, merge or publication.
