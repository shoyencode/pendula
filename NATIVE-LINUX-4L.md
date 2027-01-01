# 4L — Boundary of the maximum in the linked ELF

**Result for counter-review.** In the J3 ELF of `Demo::maximum`, the
local function `run` compares the two I32 in signed order, selects
an input and writes it to the output only after `upper` then `member`.
This is a reading of the bytes and of the preserved C, not a transfer of the
[4T proof](NATIVE-LINUX-4T.md). The first semantic link of 4T,
from the K/2 evaluator to the source block of the model, remains unestablished.

## Evidence and provenance

Internal study of 24 December 2026, after the integration of 4T.
Inspection under **Ubuntu x86-64 under WSL 2**, with GCC, binutils,
glibc and Python 3.
The J3 campaign declares the same environment according to its Git logs.
The note is the only file added,
with GitHub Copilot assistance; no change of code, of dependency,
of license or of trusted base.

`J3` refers to the campaign folder not included in the transfer copy.
Short paths are relative to `J3/evidence/build-pilot-linux/maximum`.

| Item | Recomputed SHA-256 |
|---|---|
| `pilot.elf` (21,496 bytes) | `b52dfeceee0635deb769557aaf5fd0730758d4e9700b61faa39a2018f041f529` |
| `pilot.c` | `afdfb61b1bd30d29c620b72cc100582ae0e5230182437134997e7abacd3b8c64` |
| `pilot.o` | `61b8abb4311803ecc1f1426a50db05f7c157ce8265b0d9bc8270a5e0665c778f` |
| `build.json` | `03910dbcd33b31e1978b847c1262cad20318b5aed01475cf00b00cac9d12ba18` |
| `commands.jsonl` | `ec7483c4789af532488892eb6d8993dfa9e8ef5b73d064c31e64e2bec4242f2b` |
| `J3/evidence/campaign.json` | `0b4dc083787d28756f674c1fc746efdddbf4a9ea99a5c98472ed1ba2218bae14` |
| `J3/checkout/examples/Demo.pdl` | `ad901c14334076dde07977914e8e8fa9cff4a28ac121543dd73ec36db394398f` |
| `J3/SHA256SUMS` | `e6b59b7e62725965673696727990b9cc881b86c8097de7adef9a3d6af90aef84` |

`build.json`, `git-revision.stdout` and `campaign.json` agree on
the J3 revision. The preserved source file corresponds to the same bytes
in J3 and in the integrated 4T.
The local build log records three statuses 0: emission
via `tools/PilotMaximum.lean` (Lean 4.37.1, default entry
`Demo::maximum`), C11 compilation with GCC (`-O0 -g`), then
GCC linking with `ld.bfd`. `pilot-emit.stdout` and `pilot.c` are
identical byte for byte. The counter-review rechecked 43 entries
of `SHA256SUMS`: the 35 files of `maximum/`, the three logs
`commands.jsonl`, `expectations.jsonl` and `images.jsonl` of the parent
folder, the four streams `signed-*.stdout`/`signed-*.stderr` and
`evidence/campaign.json`. It is not the whole of the campaign.

In the parent folder of the maximum, `images.jsonl` pins this image;
the log `commands.jsonl` records for `signed-elf` this same
expected hash, read back before launch. For `(-1, 256)`,
`signed-k2` and `signed-elf` each report 0, stdout
`{"value":256}` followed by LF, empty stderr, in agreement with
`expectations.jsonl`. It is a historical J3 observation on Ubuntu/WSL 2,
not a 4L trial or a measurement of the loaded image. The hashes and
local logs replace neither an external reference nor a decision
of the sponsor.

## Identify the linked bytes and the private call

`readelf` identifies an ELF64 x86-64 little-endian `ET_DYN` with the
`PIE` flag and the declared interpreter `/lib64/ld-linux-x86-64.so.2`.
In `.symtab`, `run` is `FUNC LOCAL`, section 14 (`.text`), value
`0x124b`, size `0x537` (1,335 bytes). The name `run` is common to the
roots of the pilot; the attribution to `Demo::maximum` rests on
`build.json`, the preserved emission and the literals. The section has the link
address and the file start `0x1140`; the `PT_LOAD` `R E` segment
starts at `0x1000` in both spaces. The computation of the offset therefore
gives the file range **`[0x124b, 0x1782)`**. Its SHA-256 is
`1b0bfd0ceb0722bd642fcb9b0d7bca2d6df0df82ce929f08e42c0364f38e3b8f`.
The numerical equality of the offsets and link addresses does not identify
a loaded address: for this PIE, one would have to add to it the actual
load bias, not observed here.

The preserved `REL` object places `run` at `0x22` in its `.text` (section 1,
file start `0x40`), with the same size. Over the range of `run`, the 22
entries of `.rela.text` are `R_X86_64_PC32` to `.rodata`.
With the contribution of the object's `.rodata` at `0x2008` in the ELF
(section linked at `0x2000`), the computation `S + A - P`, where `P` is the linked
address of the four-byte field, restores these fields exactly. The
1,335 bytes of the object, after replacing these fields alone in
memory, coincide with the slice of the ELF; the 22 targeted JSON
strings also coincide in the object, the image and the C. No
displacement of `run` is left to a dynamic relocation in
the inspected file. The relative direct calls of `run` all target
the local symbol `fail` at `0x1229`; they do not go through the PLT.
This matching is binary and local, not a proof of the linker.

The [internal contract](NATIVE-LINUX.md#lowered-boundary-and-c-calling-convention)
and the C (`pilot.c:15`, call at line 118) give the signature; the
saves at addresses `0x1257` to `0x1265` confirm the order and the
widths of the **SysV AMD64** call in `run`:

| Parameter | Register on entry | Location in `run` |
|---|---|---|
| `int32_t arg0` (`a`) | `edi` | `[rbp-0x44]`, 32 bits |
| `int32_t arg1` (`b`) | `esi` | `[rbp-0x48]`, 32 bits |
| `int32_t *value` | `rdx` | `[rbp-0x50]`, 64-bit pointer |
| `const char **issue` | `rcx` | `[rbp-0x58]`, 64-bit pointer |
| `uint32_t *fuel` | `r8` | `[rbp-0x60]`, 64-bit pointer |

None of these arguments is passed on the stack. The C caller supplies
three distinct, valid and writable locations, and initializes
`fuel` to 100,000 (`pilot.c:108–118`). The `int` status comes back in
`eax`, not the I32 value. On the refusal paths, `run` passes
`issue` in `rdi` and the address of the literal in `rsi` to `fail`, then
joins the epilogue without rewriting `eax` or going through the storage of
`*value`. The C of `fail` (lines 10–13) writes `*issue` and returns 1.
On success, the C caller reads `value`, not `issue`; the transport of the
process is not analyzed at the instruction level.

## Computation path in `run`

The following addresses are **link** addresses. After the
four common visits, `0x1348` (`3b 45 d4`) compares `a` in `eax`
with `b` in `[rbp-0x2c]`, on 32 bits. `0x134b` (`0f 9d c0`,
`setge al`) materializes the signed condition `SF = OF`, equality included;
`je` at `0x1355` jumps if this boolean is zero, after the `cmp` at `0x1351`,
not according to the flags of the signed `cmp`. The true branch stays
at `0x1357`, loads `arg0` at `0x138b` and stores its value at `0x1394`;
the false one jumps to `0x1399`, loads `arg1` at `0x13cd` and stores its value
at `0x13d6`. Both writes target the same candidate
`[rbp-0x34]` (`t3`), before the junction at `0x13d9`. It is the guard
of the preserved C (`pilot.c:24–40`), not the transformed block of 4T.

- **MAX-1 / `upper`** (`pilot.c:41–62`): the `cmp`/`setge` at
  `0x14b8`/`0x14bb` and `0x156c`/`0x156f` compare the candidate
  respectively with `a` then `b`. `and` at `0x157d` combines the two
  results; both operands are computed, barring an earlier fault.
  The jump at `0x158f` enters `member` (`0x15ac`) only if `upper`
  is true. Otherwise, the path calls `fail` at `0x15a2` with the
  literal at `0x23b0`: `POSTCONDITION`, `Demo::maximum::upper`,
  `examples/Demo.pdl:4:11`.
- **MAX-2 / `member`** (`pilot.c:63–84`): the `cmp`/`sete` at
  `0x168b`/`0x168e` and `0x173c`/`0x173f` test the 32-bit equality
  of the candidate with `a` then `b`. `or` at `0x1749` is likewise strict.
  The jump at `0x1758` reaches the return of the value (`0x1772`) only if
  `member` is true. Otherwise, call at `0x176b`, literal at `0x2620`:
  `POSTCONDITION`, `Demo::maximum::member`, `examples/Demo.pdl:5:11`.
- **Return of the value** (`pilot.c:85–86`): loading of the pointer `value`
  at `0x1772` and of the candidate at `0x1776`; `0x1779` (`89 10`) writes
  32 bits to the address pointed to. `0x177b` sets `eax` to zero; the common
  epilogue is `leave` at `0x1780`, `ret` at `0x1781`.

Each budget test loads the 32-bit counter and tests it; on
non-zero the path decrements it by one unit, otherwise it calls `fail`
with `EVAL_LIMIT` and leaves `run`. The order of the sites was checked
against the C and linked literals. All the sites below are in
`examples/Demo.pdl`; the budget diagnostic contains neither `owner`
nor `clause`, even when it occurs in a clause.

| Part | Addresses of the `test`, in order | Sites line:columns, in the same order |
|---|---|---|
| Body, common prefix | `126f`, `12a3`, `12d7`, `1311` | 7: `3, 8, 6, 11` |
| Body, true (`a >= b`) | `135d` | 7: `18` |
| Body, false (`a < b`) | `139f` | 7: `25` |
| `upper` | `13df`, `1413`, `1447`, `1481`, `14c7`, `14fb`, `1535` | 4: `30, 25, 18, 28, 41, 34, 44` |
| `member` | `15b2`, `15e6`, `161a`, `1654`, `169a`, `16ce`, `1708` | 5: `30, 26, 19, 28, 40, 33, 42` |

There are therefore 20 budget sites in the bytes, but **19 debits** on
a complete path: `4 + 1 + 7 + 7`. With the 100,000 credits of the
launcher, this trace would leave 99,981 credits at the return of the value. It is
a static count, not a measurement of duration or an exercise of the
refusals; no precondition is emitted for this witness.

## How far the link goes

| Status | Level | What 4L retains |
|---|---|---|
| **Proved** | Lean model 4T | On all I32 pairs, the inverted signed guard **with permutation of the branches** preserves the normal return, the value, `upper` and `member`. The proof depends on `propext`; it is neither a [K/1](PROFILE.md) nor a [K/2](PROOF.md) certificate. |
| **Observed** | K/2 witness and 4T model | 4T structurally recognizes the body and the clauses of the typed witness. Its comparisons of values are trials, not a universal simulation. |
| **Observed** | K/2, C, object and J3 ELF | The [generator](tools/PilotMaximum.lean) and the [evaluator](Pendula/Eval.lean) follow a visit order corresponding to the reading of the C and of `run`. Declared provenance, linking of the bytes and J3 agreement on the signed case above; no semantic equivalence of compilation. |
| **Assumed** | Static interpretation and call | Decoding by the tools, meaning of the x86-64 instructions, SysV convention and memory preconditions of the C call (pointers distinct, valid, writable during the call). |
| **Unknown** | Semantic transfer and execution | No theorem from `UnitK.run` to the model or to the emitted C, nor a proof from C to the linked instructions. Actual address, loaded bytes and dependencies not checked; other host, other build and process channels not qualified. |

**First missing link.** On the recognized typed witness, one would have to
establish, for every admitted I32 pair, that `UnitK.run` and the source block
of 4T give the same normal return and the same evaluations of
clauses. `evaluate` and `invoke` are `partial`; their equations are
not unfolded by this proof. The J3 path alone has another first
obligation not established: semantically relate `UnitK.run` and the preserved
C for the same typed values, with the order of visits, the
budget and the first observable outcome. The resemblance of the checks
discharges neither this obligation nor that of the passage from C to ELF.
The transformed variant was neither lowered nor linked in the J3 image.
The K/1 subject fixed by hand and the check of references by OpenSSH
remain distinct.

For the static counter-review, from the private directory of the maximum:

```bash
set -euo pipefail
export LC_ALL=C
sha256sum pilot.c pilot.o pilot.elf
cmp pilot.c pilot-emit.stdout
readelf -hW -lW -SW -sW -rW pilot.elf
readelf -SW -sW -rW pilot.o
dd if=pilot.elf iflag=skip_bytes,count_bytes skip=$((0x124b)) \
  count=$((0x1782-0x124b)) status=none | sha256sum
objdump -d -Mintel --disassemble=run pilot.elf
```

These commands restore the data of the inspection, not the
matching by themselves. To reproduce the comparison,
take up the 22 PC32 entries whose object offset is in
`[0x22, 0x559)`: `S` is `0x2008` and `P` is `0x1229` plus the
offset of the entry. Compare the four little-endian bytes of
each `S + A - P`, then the complete slice adjusted in this way and the
literals designated. The 20 sites are counted in the disassembly;
the count of 19 follows only one of the two paths of the body.

Read-only under Linux: no execution or rebuild of
the image, no replay of a certificate, no change of verdict.
Stop for 4L counter-review; no J4, no acceptance, no publication.
