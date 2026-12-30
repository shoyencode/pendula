# 1B — Certificate replay and decision to move to 1C

**State:** concordant development replay on Windows x64, and Ubuntu
under WSL 2. On 21 December 2026, the sponsor
accepted WSL 2 in place of a physical Linux machine and authorized the
experimental front end 1C. This move counts neither as an independent review of the checker, nor
as a redistribution qualification, nor as an authorization to publish.

## Obtain the toolchain independently

Source: [Lean 4.37.1, official publication](https://github.com/leanprover/lean4/releases/tag/v4.37.1),
revision `6be762c4573d467cf3159beda61a8e74cc269a36`. During the connected
preparation, fetch the host's archive separately from the certificate. Compare
the SHA-256 with the official publication **before** extraction. Do not replace
a system installation. Keep `LICENSE` and `LICENSES` with the distribution.

| x86-64 archive | Published SHA-256 |
|---|---|
| `lean-4.37.1-windows.zip` | `9d68c16e1b2c98cc7ffd6540ffaa1c4bc58cb0690263a7d7c892fe9d329df463` |
| `lean-4.37.1-linux.zip` | `989267d989e6fa830df3106dc5fccddc97abf63e3ad9e19e697f47df62e5094c` |
| `lean-4.37.1-linux.tar.zst` (used under WSL 2) | `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1` |

On Linux, check the archive with `sha256sum lean-4.37.1-linux.zip`, unpack
it in a private directory, select the extracted `bin` and
check `lean --version` and `lean --githash`. Do not use a manager
that would download a toolchain at check time. The tools for reading
archives and computing hashes are not part of the certificate.

## Freeze a candidate before exchange

These raw Windows hashes are **comparison marks**, not
approvals. The operator must examine the checker and keep their own
reference read-only, independently of the files proposed by the agent.
In case of divergence, stop before any execution. No conversion of line
endings of the transferred files.

| Input | SHA-256 of the Windows copy |
|---|---|
| `Replay.lean` | `0f82786f27458d7b5bef20f2ab061ae6ec0a55e804277104f190e2e09a0ed010` |
| `TestReplay.lean` | `1c2204a41447257d6bb88341082c473c9532cd95aed481675ae9ff045b928f53` |
| `certificates\maximum.pcert` | `a4852d411a6f83e7a3dcd61811dbefc3958eba4884f2331d91bedfcc0c464e0f` |
| `lean-toolchain` | `a06f7c65317cd9e1008ab47c3d57d9f7c096b82188dc0d7c3c0e4933ae7d3f89` |

### Protocol on both hosts

1. Use Windows x64 and Ubuntu x64 under WSL 2 or native Linux. Note version, architecture,
   available memory and process limits. Under Linux, note `uname -m`,
   `uname -r` and the distribution. Use a new space, without a producer,
   without an extension, without `.olean` files of the project or an additional
   local import path. Never execute a checker supplied with a proof
   without having qualified it separately.
2. Check the hashes of the four inputs above, via `Get-FileHash`
   on Windows or `sha256sum` on Linux. Isolate the network. Execute separately
   the two [replay and corpus](README.md) commands for the host.
3. Record standard and error outputs, statuses of the two processes and
   identities of the inputs. The line of the check must be exactly the one
   expected. The corpus checks the outputs of 16 processes, including a modified
   subject, MAX-2 omitted, well-formed but logically incorrect rules,
   a hole, an axiom attempt and a solver success without a term.
4. Send the same certificate back from Linux to Windows and replay it in a
   clean copy of the trusted checker. Compare both directions, not only
   the number of successes. A difference of inputs makes the results not
   comparable; a difference of verdict with equal inputs blocks J1a.
5. Have the reviewer record the reference they approved, the
   dependencies and the reservations. A handover of a candidate package or an agreement
   of the kernel does not count as a human signature.

## Compatibility trial of 21 December 2026

Ubuntu x86-64 under WSL 2. Unpack Lean into a private directory, check its
SHA-256, and add its `bin` to `PATH`. Then use the Linux commands of the
[guide](README.md).

The four inputs of the table above were copied identically into
a private directory of the Linux file system. The replay and the corpus
ran there in isolated network spaces with `unshare --user --map-current-user --net`.
The certificate brought back had the same hash and was replayed under Windows
in a clean copy. The network isolation of Windows was not established.

| Observation | Ubuntu under WSL 2 | Windows x64 |
|---|---|---|
| K/1 replay `max-i32` | MAX-1 and MAX-2 accepted, `axioms=#[]` | Same verdict on return |
| Corpus | 16 expected results | 16 identical results, in the same order |
| Statuses of the replay and the corpus | 0 and 0, empty standard errors | 0 and 0, empty standard errors |

Both verdicts state `publication=NO`. These observations bear on
the typed program fixed by hand, not on a compiler or a binary.
WSL 2 shares the Windows host. The observations do not extend to all
Linux installations. The independent review remains to be documented.

## Form to be filled in by the independent operator

| Item | Windows x64 | Ubuntu x64 under WSL 2 |
|---|---|---|
| Machine, OS, kernel, provenance of Lean | Host not recorded | Host not recorded |
| Hashes checked against an approved external reference | To be confirmed | To be confirmed |
| Local development replay | K/1 accepted, MAX-1 and MAX-2, empty list of axioms | Same verdict |
| Development corpus | 16 expected results observed | 16 identical results |
| Independent offline replay in both directions and logs | Pending | Pending |
| Observed budget, review of licenses, reviewer and authority to proceed | Pending | Pending |

**Limits and stop.** The file is limited to 1,024 bytes; adding the
declaration to the kernel gets a limit of 1,000,000 internal heartbeats and
a depth of 512. This does not bound the whole process. Measure wall-clock time
and maximum memory separately, then set the acceptance ceilings with
the quality lead before widening the corpus. No overrun is solved by disabling
a check.

**Distribution.** This experiment uses Lean separately, without including its
binaries in Pendula. The core is under [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSE).
The [binary notices](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSES)
notably include the LLVM exceptions and components under LGPL. Before any
bundling, the licensing officer must check for each archive the
components actually delivered, notices, obligations relating to sources and
conditions for replacing the libraries. No legal opinion given here.

The evidence still pending remains required for an official qualification.
The trials of the K/2 front end do not replace that evidence.
