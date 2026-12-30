# 3A — Internal interfaces of the native Linux pilot

This contract describes the lowering and its V6 harness,
the [3C build](BUILD-PILOT-LINUX.md) and
the [3D addendum on outputs and sites](NATIVE-LINUX-3D.md).
The path retained for v0.1 is **K/2 → restricted C
→ ELF64 Linux x86-64** (SysV conventions via the C toolchain). The frozen
observations bear only on Ubuntu x86-64 under WSL 2; WSL 2 is not
a prerequisite of the future product. The pilot remains outside the CLI and outside the
[local packages](DISTRIBUTION.md). This internal contract publishes neither ABI,
nor format, nor runtime.

## Admission and closure

In [PilotMaximum.lean](tools/PilotMaximum.lean), `load` reads a single
UTF-8 `.pdl` and calls `build` on this module. The
[front end](Pendula/Compiler.lean) types the whole unit, without resolving
imported files on disk; `build` evaluates its constants. `lower`
then chooses a non-constant root by its qualified name. Entry
absent or constant: `ENTRY`. A record or a table declared
in the unit is enough to have emission refused, even without a reference
from the root.

| Root (`Entry`) | Required signature | Lowering closure |
|---|---|---|
| `Demo::maximum` (default) | Two `I32` → `I32`, exactly two `ensures`, no `requires` | Root alone. `upper` and `member` are the names of the [witness](examples/Demo.pdl), not names imposed by the filter. |
| `Precise::successor` | One `I32` → `Result<I32, single reason>` | Root alone. The filter requires a single reason, not its spelling `Limit`, which comes from the [witness](examples-precise/Precise.pdl). |
| `Precise::incrementOrKeep` | One `I32` → `I32` | Root and, if used, `Precise::successor`, non-constant, declared before it and of the signature above. The call is admitted only in the body of the root; no call in the callee or in a clause. |

`emitExpr` accepts, for the three roots, local references (including
`result` in a postcondition), `I32` literals within range and `Bool`,
`if`, signed `>=`, `=`, strict `and` and `or`. The precise mode adds signed
`<`, checked `+`, `implies`, `ok`, `error`, `case` on a result with a
single reason and the equality of such results (tag, then payload only
for `ok`). The `case` binds the payload only in the `ok` branch. There is
neither a `Bool` parameter at the C boundary, nor a reference to a global constant
in the closure, nor `as_int`, subtraction, `bind` binding outside `case`, general
call, recursion or nested `Result`. A term that K/2 accepts may
therefore be outside the pilot.

The emission walk inspects the bodies and clauses of the functions of the
closure, even the subtrees not executed. A function not called
is not lowered. `emitFile` writes the C on stdout only after complete
success; on a handled refusal, status 1, empty stdout and a JSON diagnostic
on stderr (`PILOT_UNSUPPORTED` for the filter, with site and owner,
clause and detail if supplied). The harness then starts neither compilation nor
linking. See `dead-branch`, `clause-rhs` and `dead-callee-clause` in
[the corpus](tools/test-pilot-maximum.py).

## `Lowered` boundary and C calling convention

`lower : Entry → UnitK → Except Issue Lowered` returns `name`, `arity`,
`resultReason` (reason of the root's return, or absent) and `definitions`
(C text: `fail`, types of the precise mode, possible `callee`, then `run`).
`assembleLinux` concatenates `linuxPreamble`, these definitions and `linuxDriver`
into **a single C unit**; it does not retype K/2 and does not run the
toolchain. The preamble requires the macros `__linux__` and `__x86_64__`;
`runTool` tests Linux, while the harness specifically requires Ubuntu
x86-64/WSL 2. It is `main` that decodes the arguments, allocates the outputs and
serializes the observation.

| C symbol | Parameters in the actual order |
|---|---|
| `static int run` (`maximum`) | `int32_t arg0, int32_t arg1, int32_t *value, const char **issue, uint32_t *fuel` |
| `static int run` (`successor`) | `int32_t arg0, struct result *value, const char **issue, uint32_t *fuel` |
| `static int run` (`incrementOrKeep`) | `int32_t arg0, int32_t *value, const char **issue, uint32_t *fuel` |
| `static int callee` (if emitted) | Like `run` for `successor`, then `const char *const *pre_issues` only if the callee has preconditions. |

Scalars are passed by value; aggregates do not cross
the call by value. `struct result` contains an `enum result_tag` (`result_ok`
or `result_error_0`) and an `int32_t payload`. The single error tag
represents the declared reason, not a table of reasons; its payload is
not significant. The C uses `bool` for boolean temporaries.
No size or binary layout of an aggregate is promised to an
external consumer.

The pointers designate valid locations supplied by the caller:
an output of the right type, a writable location for the diagnostic
pointer, a writable shared counter, all alive during the call.
`run` receives these addresses from `main`; `callee` receives a temporary of
the caller and the same pointers `issue` and `fuel`. The compound array
`pre_issues` is supplied at each site, in the order of the preconditions;
only the call in progress uses it. `fail` writes into `*issue` the address
of a C literal (static duration) and returns 1; the failure of `callee`
propagates as such as status 1, with the same diagnostic. Status 0 makes
`*value` usable, only after the postconditions; it does not make
`*issue` usable. At status 1, no return value is
usable. `error(Limit)` is a normal value of status 0.

## Order and budget

`emitFunction` follows `invoke` and `checkClauses` in
[Eval.lean](Pendula/Eval.lean) for this fragment: preconditions in their
relative order, body, then postconditions in their relative order, including
on a business result in error. Stop at the first fault.
The operands and the argument of the call are computed before use; a
binary visits the left then the right, except `implies`, which skips the
right if the left is false. `and` and `or` evaluate both sides
unless an earlier fault occurs. `if` and `case` compute only the branch taken.
`+` computes two I32 in `int64_t`, checks the bounds, then reduces to
`int32_t`, even in a clause.

`evaluate`/`visit` and `emitExpr` debit one unit before each node
actually visited, references, literals and call node included.
`UnitK.run` and `linuxDriver` start from a budget of 100,000 shared between
root, clauses and calls; the decoding of the arguments is not debited from it.
`build` has its separate budget of 100,000 per constant. The node that would
need the 100,001st visit gives `EVAL_LIMIT` at its own site, not
a process timeout or an `OVERFLOW`. The cases `budget-100000` and
`budget-100001` distinguish the return of `2147483647` and the stop at the site
`budget-over.pdl:16:21` without a clause.

## Launcher: arguments, status and observation

`read_i32` requires an optional `-` followed by at least one ASCII digit
(`0`–`9`), without space, `+`, separator or prefix; `strtoimax` in base
10 and the range check exclude any value outside I32. A wrong
arity is handled before the argument values. This decoding is stricter
than `readArg`/`String.toInt?` of K/2 (the counter-review cites `1_0`).
`oracle` uses `UnitK.run`, **not** `lower`, and writes on stdout both
the normal outcome (status 0) and the handled diagnostic (status 1).
The agreement bears only on the cases and spellings compared.

`linuxDriver` emits a UTF-8 JSON object followed by LF on stdout, without
a version field; stderr stays empty in normal operation. V6
(`elf_record` and `elf_outcome` in [the harness](tools/test-pilot-maximum.py))
checks the form and the status, but not the correctness of the observation:

| Status | V6 class | Exact fields and meaning |
|---|---|---|
| 0 | `result` | `{"value":3}` for the scalar roots; `{"kind":"ok","value":1}` for `successor`, with a signed I32 integer, never a boolean or a float. |
| 0 | `business-error` | `{"kind":"error","reason":"Limit"}` on the witness `successor`, without `value`. V6 validates a non-empty string, not the declared reason; `compare` imposes the literal expected value. |
| 1 | `k2-diagnostic` | `ARGUMENT`: `tag` alone. `ARITY`: `tag`, `owner` equal to the root. `EVAL_LIMIT`, and `OVERFLOW` outside `maximum`: `tag` and site. `POSTCONDITION`, and `PRECONDITION` outside `maximum`: `tag`, site, `owner`, `clause`. V6 admits the root as owner and also `Precise::successor` for `incrementOrKeep`. None of these diagnostics carries a value. |
| 2 | `incompatible-status` | The launcher ignores `SIGPIPE` in its own process. If it cannot establish this disposition, it attempts to write `pilot: SIGPIPE` on stderr. If `puts`, `printf` or `fflush(stdout)` fails (including on a pipe without a reader), it attempts to write `pilot: stdout`. In both cases, no byte emitted counts as a K/2 result. |

`observation` uses the site of the K `Token` when it exists: `file`
(path passed to `load`), `line`, `column` (from 1). The
[lexer](Pendula/Parser.lean) brings CRLF back to LF before counting by
character. A false
clause gives its label and the owner; the site is the label,
except for a precondition of the callee, where it is the call site
(`positive`, `pre-order.pdl:17:8`). `upper`, `member`, `next`, `atLimit`
and `nonNegative` illustrate the positions of labels. `OVERFLOW` and
`EVAL_LIMIT` keep the site of the node without inventing an owner or a
clause, even in a clause. `ARITY` and `ARGUMENT` have no site.
The `observedResult` field of the postcondition K/2 `Issue` is not
serialized. There is neither an independent source map nor a position
deduced from the ELF; V6 only checks that the site is complete, with a
non-empty file and positive integer coordinates.

## V6: identity, collection and comparison

`build` separates the emission (`lake --no-cache env lean -DwarningAsError=true`),
the compilation into an object (`gcc -std=c11 -O0 -g -Wall -Wextra -Werror -pedantic`)
and the GCC linking with `ld.bfd`. `readelf` keeps the inspections and the
harness checks ELF64 x86-64, a `REL` object, a `DYN` or `EXEC` executable and
the interpreter `/lib64/ld-linux-x86-64.so.2`. `pin_image` memorizes the
absolute path and the local SHA-256 in `images.jsonl` (`private-campaign`).
`observe_elf` opens two distinct collection files, then checks
that the image is a regular file according to `lstat` and reads its
hash again. `image-unreadable` (notably an absent file or a symbolic
link) and `image-mismatch` forbid the launch. This check
of the file is not atomic with `Popen`, does not authenticate a
reference and attests neither the loaded image nor its dependencies.

The launch is direct, without a shell, with `LC_ALL=C`. A `Popen`
error gives `launch-failed` and the available `errno`, without concluding to a
loader cause. The timeout (120 s for the real pilot) bears on
the waiting for the direct child; on expiry it is killed then reaped
(`timeout`, status after the stop logged separately). A negative return
gives `signal`. The harness imposes neither an output quota nor management of
the process tree. After a normal end, it first rejects any
status outside 0/1, then examines stdout, checks the form and its agreement
with the status, and finally requires an empty stderr.

`elf_record` distinguishes `missing-output`, `truncated-output` (no
LF), `extra-output` (bytes after the first LF or non-blank content
after the object), `malformed-output` (invalid UTF-8 or JSON, duplicates,
non-standard JSON constants) and `invalid-record` (expected object or form
absent). The LF must be the only one and the last; the reader
tolerates space, tab and CR around the object on that line,
unlike the compact form emitted. `unexpected-stderr`, an
`incompatible-status` or a collection I/O error
(`collection-failed`) deliver no observation. The 3D corpus simulates
a failure to read the attributes of stderr after a return 0, even if
stdout contains a complete object. The streams are kept as bytes, separately from
decoding, as far as the collection allows it.

`commands.jsonl` links input, command, folder, provenance,
expected and observed hashes, launch, timeout, status (or absence),
class, signal or `errno` as the case may be, and names of the stream files
relative to the campaign folder. The presence
of bytes on stdout, even a plausible object, does not count as a result.
`compare` separately compares the status and the object of the oracle then
those of the ELF with the literal expected values of the harness, recorded in
`expectations.jsonl` but not read back for the comparison; it
thus checks the facts of the case, not the translated text. `refuse` compares
the emission diagnostic with a distinct expected value. The
[V6 corpus](tools/test-pilot-observation.py) checks the collection and its
log with a small test ELF, inert data and a simulated `EACCES`
refusal, independently of the K/2 differential.

## Transition matrix to be examined, not a 3C/3D decision

The handover and the counter-review of the candidate of 24 December 2026
report ten identical C sources at identical logical paths, 31
expected values (28 K/2–ELF agreements, of which 15 values, 1 business error and 12
diagnostics; 3 emission refusals), 29 V6 trials and seven distinct K/2
regressions. Host observed: Ubuntu x86-64 under WSL 2, with GCC, binutils,
glibc and Python 3; pre-existing toolchain Lean 4.37.1.
These are results of the frozen record, not trials of this
documentary handover. The identifiers V1–V6 below take up the
Linux part of the historical framing, without adopting its proposals
as decisions.

| Axis | Observed in the base | To submit to batches 3C and 3D | Out of scope of this batch |
|---|---|---|---|
| **V1 — Values, toolchain and packaging (3C)** | `v1-1` to `v1-7`: signs, equality, bounds, value greater than 255; phases and ELF inspections separated. | Identify toolchain, provenance and dependencies per phase; define the content and acceptance of the Linux package separately from the current source packages. Decide whether and how to exercise stack, registers and arguments beyond the registers, counting the pointers. | Public ABI, redistribution qualification, byte-for-byte ELF reproducibility. |
| **V2 — Call and outcomes (3C/3D)** | `successor-*` and `keep-*`: `ok`, `error(Limit)`, scalar fallback and acyclic call. | Fix the private signatures retained, the tags and the payload; compare the value returned by the process with the independent expected values and with K/2. | General calls, nested `Result`, stock or 2E witness as native cases. |
| **V3 — Clauses, inputs and location (3D)** | `v3-upper`, `v3-member`, arity/range, `caller-pre-first`, `callee-pre-site`, `callee-post-*`; token sites, no map. | Relate to the original positions in LF and CRLF; decide logical path, identity of a possible map and handling of an absent or stale site. Freeze the common comparable spellings. | Invented location, complete debugger or obligation of complete DWARF. |
| **V4 — Order and arithmetic (3C/3D)** | `callee-overflow` and precise witnesses: checked addition, guard at the bound, order of clauses; rules of operands read in the code. | Choose the mandatory cases distinguishing order, first fault and short circuit, including in clauses, for the operations actually retained. | Presenting subtraction or any other operator not admitted as already exercised. |
| **V5 — Filter, budget and Linux replay (3C/3D)** | Three located refusals, thresholds 100,000/100,001, differential on a single Ubuntu/WSL 2 environment. | Freeze the positive/negative set and the replay method on an identified Linux candidate; keep expected values, statuses, first differences and paths not carried out. Calibrate repetitions and environment ceilings without changing the K/2 budget. | Qualification of all Linux systems, other active target, J3 decision. |
| **V6 — Runtime, transport and identity (3D)** | 4 observations admitted, 20 rejections of output/format/status, 1 signal, 1 timeout and 3 non-launches; hash of the file before launch. | Freeze startup, protocol (including possible versioning), statuses and closed-channel policy; decide the cases and the collection to require for absent dependency, interruption, short or failed writes, and resource limits. | Attestation of the loader, complete runtime, identification of an OS cause by the text of stderr. |

An agreement of the corpus is neither an equivalence of the fragment nor a
machine proof; the identity of the ten C files is not the reproducibility of the
binary. The [K/2 proofs](PROOF.md) concern their model, not the C
or the ELF, and remain distinct from the check of references with OpenSSH:
a signed reference is not a proof. The [K/1 subject](PROFILE.md)
fixed by hand does not designate this typed K/2 unit. A refusal of the pilot
is not a refutation; a check that is absent, interrupted or stale
is indeterminate. Stop for documentary counter-review, without opening
3C, 3D or J3.
