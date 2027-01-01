# Pendula Proof — local proof of the K/2 model

`prove` builds justifications from a `.pds` snapshot, records
them as **data** in a new `.pcert`, then has them checked.
`verify` redoes the check without running the search again. `Verify.lean` is
the independent entry point: it imports neither `Main.lean` nor the `Search` engine.
The scope is the whole library, imports included.

Since batch 1F, the [diagnostics and presentation options](DIAGNOSTICS.md)
are common to the front end and to the independent checker. The 1E certificates
remain usable. The short mode `verify` requires an explicit selection
in `pendula.verify.json`; it never guesses the latest package.

## One same implementation, two different guarantees

In [Demo](examples/Demo.pdl), `incrementOrKeep` only requires that the
output be not lower than the input. For 0, the contract allows 0 **and** 1.
The body does return 1. The diagnostic `NON_UNIQUE` bears on what the
contract authorizes, not on two different executions of this body.

In [Precise](examples-precise/Precise.pdl), the body is the same. Two
clauses additionally require keeping the upper bound and returning the successor
in all other cases. The implication does not compute the successor at the
upper bound. The variant is in a separate folder so that the
strict profile can be established without excluding a function from the candidate.

| Folder | Body respects the clauses | Uniqueness | Local strict decision |
|---|---|---|---|
| `examples` | Proved for the four functions | Refuted for `Demo::incrementOrKeep` | `REFUTED` |
| `examples-precise` | Proved for the two functions | Proved | `PROVED` |

## Produce and replay

Start from a trusted installation of Lean 4.37.1 and of Pendula.
The [build instructions](README.md) give the paths for
Windows x64 and Ubuntu x64 under WSL 2. Use **the root of this installation**
as the current directory, not a project supplied by the author of the certificate.
The sources to check form a flat folder of `.pdl` files. Keep
the package and the certificate outside this folder.

### Windows, deliberately too weak example

```powershell
$pkg = lake env lean --run Main.lean snapshot examples .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean prove $pkg original.pcert examples
$LASTEXITCODE
lake env lean --run Verify.lean $pkg original.pcert examples
$LASTEXITCODE
```

The last two operations must each return **1** with
`NON_UNIQUE` and `strict=REFUTED`. The file keeps the witness and the
valid proofs of the other obligations. Its existence is not a success.
To try the strict variant, replace `examples` with `examples-precise`
and choose another certificate name. The output is never overwritten.

### Ubuntu, precise variant

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples-precise .) &&
"$p" prove "$pkg" precise.pcert examples-precise &&
"$p" verify "$pkg" precise.pcert examples-precise
```

### Independent replay, including from one host to the other

Transfer the `.pds` **without renaming it**, the `.pcert` and an exact copy
of the expected sources, without LF/CRLF conversion. Never take the producer's
Lean objects as the trusted environment. The checker needs
the modules of the front end, the snapshot, the proof and the diagnostics.
Neither `Search.lean` nor `Comparison.lean` is necessary.
From its own trusted root, it is enough to build the corresponding
subset then to run, with the real paths:

```text
lake --rehash build +Pendula.Command
lake env lean -DwarningAsError=true --run Verify.lean SNAPSHOT.pds DOSSIER.pcert SOURCE_DIR --verbose
```

The reader checks the freshness of the sources before and after the replay. Only
a status 0 and a conclusion `K/2 strict=PROVED` with the expected identities
establish the local strict profile. In detailed or JSON mode, the `snapshot` and `subject`
hashes must agree between hosts; the `host` field identifies the checker.
The `.pcert` of the [K/1 demonstrator](PROFILE.md) is not interchangeable.

## Reading the results

| Process status | Meaning |
|---|---|
| 0 — `PROVED` | For each function, the kernel accepted the four obligations and their composition. |
| 1 — `REFUTED` | A strict requirement is contradicted: empty domain, fault or non-uniqueness, for example. Consult the line of the function. |
| 2 — `INDETERMINATE` | Missing justification, limit, absent tool, stale inputs or disagreement of the evaluators. No strict success. |
| 3 — `CERT_REJECTED` | Invalid proof file, wrong subject, incomplete inventory or rejected term. This does not refute the program. |

An interruption or a missing output never counts as success. One checked
refutation of a requirement is enough to refuse the profile, even if another
question remains open. An invalid certificate interrupts the check:
no partial favorable report is published.

| Field or diagnostic | Question and interpretation |
|---|---|
| `domain` | Does an admissible typed input exist? `EMPTY_DOMAIN` blocks a proof by vacuity. `UNDEFINED_PRE` indicates a fault in the evaluation of the preconditions. |
| `execution` | Are the preconditions defined and does the body return, on every admitted input, a declared value or error respecting the postconditions? This includes the calls and the bounds of intermediate computations. |
| `defined` | Can the postconditions be evaluated on the candidate typed outcomes in the order of the clauses? `UNDEFINED_POST` indicates a computation fault in a clause. |
| `unique` | Does the contract alone exclude two distinct outcomes for a same input? `AT_MOST_ONE` does not prove the existence of an outcome. |
| `VACUOUS`, `CONDITIONAL` | The universal property is not enough: the domain is empty or its inhabitedness is not established. |
| `counterexample.allowedResults` | For the input on which the body fails, another answer may be allowed. It is checked without calling the body. For a non-uniqueness, two answers are supplied. |
| `CONTRADICTORY_POST` | For the admissible input displayed, no typed outcome satisfies the contract and the clauses are defined. This diagnostic is stronger than a failure of the body. |
| `OPEN` | Obligation without a term: number of parameters, expansion into branches or inconclusive search. |

## Trust boundary and operation

1. **Reading.** From the closed package, the front end rebuilds K/2. The
   [second reader](Pendula/Proof/Reader.lean) checks each declaration, resolved
   name, type, call, branch and clause against the syntax tree. The
   constants are reevaluated. The list of functions to check never comes
   from the certificate.
2. **Meaning.** The [reference semantics](Pendula/Proof/Semantics.lean)
   expands the acyclic calls, including the obligations of the callee.
   It represents the paths by choices, exclusions, faults and returns.
   The checks of the postconditions precede the return of the body. The two
   outcomes used for uniqueness are independent and do not consult
   the body. I32 integers are shifted by 2³¹ into the naturals; a
   signed computation is represented by the difference of two linear sums.
   I32 operations check their range; `as_int` lifts this constraint
   only for the explicitly widened logical operations.
3. **Untrusted search.** [Search](Pendula/Proof/Search.lean) looks for
   an assignment or eliminates variables by positive combinations of
   bounds. Not finding an integer assignment does not by itself justify
   impossibility. On a failure of execution, the assistant fixes the witness
   inputs and searches separately for an allowed answer.
4. **Inert certificate.** Versioned canonical JSON, identities of the package and
   of the subject, then one record per function. Each answer contains
   naturals describing an assignment, weights per branch or a
   [case split](#case-splits), or an unknown marker. No script, plugin, module path, axiom or
   free Lean term is accepted. The clause labels and the diagnostics
   are rebuilt, not copied from an answer of the producer.
5. **Check.** To exclude a branch, the weights produce an impossible
   inequality: the constant term on the left is strictly greater than
   that on the right and each of its coefficients is at least as large.
   The variables are natural. [Logic](Pendula/Proof/Logic.lean) proves
   that covering all the branches in this way excludes any witness. The
   [Lean kernel](Pendula/Proof/Kernel.lean) must reduce the conditions of the
   rebuilt terms and accept the conclusions of the [model](Pendula/Proof/Model.lean)
   up to `Model.Strict`. The axiom dependencies of each declaration
   are checked; the list must be empty. The witnesses are also replayed
   in the concrete K/2 evaluator.

During successive checks in a same process, the kernel loads
the modules of the trusted model only once. Each proof starts again from
this immutable base, without reusing the declarations of another proof,
the sources, the witnesses or the verdicts. A change of import paths
interrupts the check. Restart the process after updating the checker.

**What remains assumed.** `Model.Strict` bears on the rebuilt
symbolic representation. The common parsing, the reader, the
translation into this model, the correspondence of values, the reification of the
data, the installed Lean modules, the kernel and the host environment remain
trusted. There is no general proof of the fidelity of the front end,
of the concrete evaluator or of a binary. An empty list of axioms does not
make them infallible. The same kernel is used on both hosts.

## Case splits

A proof by expansion writes every path of a formula out. A certificate may
instead split on one inequality at a time. It gives the shape of the split,
as a string of `N` (node) and `L` (leaf) in preorder, and one list of weights
for each path that the split leaves. It names no inequality: each node takes
the first one left in the formula, and a path on which the formula is already
false needs no weights. The [split theorem](Pendula/Proof/Split.lean)
concludes that the formula is empty when the weights close every path.

A certificate that holds a split has the format of its library followed by
`:splits`, for example
`pendula-proof/2.1:library:strict:axioms=none:splits`. The other certificates
keep their format.

The search splits only a question that is over the limits of expansion below.
The splits of a function can still be too heavy for the official checker's
kernel limit. So `prove` asks that checker first: it keeps the splits of a
function only if they are accepted within the limit, and if the run and the
certificate stay within theirs. Otherwise those questions stay open. A split
that is thrown away this way has still cost its check. `prove` adds up this
work, and past half the allocations of a run, where a check that ends on the
kernel limit counts for a sixteenth of a run, it tries no other split: those
questions stay open, and counterexamples are still looked for. A function that a
split left out this way could have proved says so with `SPLIT_BUDGET`. `diff` and
`mutations` do the same by comparing again without splits. `verify` on a
certificate that it is given is unchanged.

The trees of one function, all questions together, have at most 8,192 nodes
(in `diff` and `mutations`, each compared question counts by itself). Listing
the paths of one question may walk at most 10,000,000 formula nodes. A file
in which a single tree has more than 8,192 nodes is refused when it is read, with
`CERT_REJECTED`. When the trees pass that limit only together, or when the walk
passes its own limit, the check ends with `BRANCH_LIMIT`. The limits of 8,192 formula
nodes, 256 branches and 96 inequalities per branch below bear on expansion,
not on splits. The limit of 256 on the sum of the weights holds for each path.

## Records and proof versions

Libraries that declare a `record` use profile 2.2
`pendula-proof/2.2:library:strict:records:axioms=none`. Historical units
without a record keep profile 2.1. The checker imposes the version of
the library: replacing the version in the certificate is not enough.

The second reader rebuilds the nominal types and the fields from the
declarations, including those of imported modules. It checks the name and the
type of each field built or selected. The uniqueness proof compares
two independent results, **all fields included**. A guarantee that
fixes the quantity but forgets a boolean may let two values through.
For a `Result`, two errors of the same reason are equal independently of the
unused slots of their payload.

**Common limits.** The search is incomplete. Per operation:
65,536 steps of symbolic expansion and counting, 32 slots
in total. Each I32 or Bool leaf occupies one slot in the order
of the declared fields, depth first. A `Result` outcome adds a tag
after the payload. Reserve two distinct output blocks, each of at least
two slots. Per question: 8,192 formula
nodes for the expansion, 256 branches and 96 inequalities per branch.
Elimination limits the products of bounds to 1,024 per variable and the
checker limits the sum of the weights to 256 per branch. A function with a
formula of more than 5,000,000 nodes is not built: its questions stay open with
`BRANCH_LIMIT`. Maximum size of the certificate: 1 MiB. Each checked function
has a budget of 20,000,000 internal heartbeats and a depth of 4,096, and all
the checks of a run together 1,000,000,000 allocations: past that, the run
ends with `KERNEL_STEPS` and no result. These bounds are neither
a guarantee of duration nor a memory ceiling for the whole process.

## Bounded tables and profile 2.3

A table declaration, even unused or imported, selects
`pendula-proof/2.3:library:strict:tables:axioms=none` for the whole library
(capture `2E.1`). The reader itself rebuilds the qualified name, the capacity
2, the nominal payload and its fields `quantite: I32, titulaire: I32` in this
order, as well as the types and arities of the four primitives. A table cannot
be a field or a constant. There is no fallback to 2.1 or 2.2.

The block of seven slots contains the natural length, followed by two
triples `(key, quantite, titulaire)` of biased I32. The length selects
the present prefix: the keys there are strictly increasing in signed order.
Each unused I32 encodes zero (`2147483648`), without serving as a sentinel.
A zero pair associated with key zero is therefore present when the length
is 1. The validity of the block precedes the preconditions of the input; each
candidate is also constrained by its own type. In a `Result`, the
tag follows the payload; `0` means success. An error does not interpret the
unused slots of a table payload.

A read distinguishes presence and absence; insertion tests the duplicate
before saturation, without overwriting; removal compacts and resets to zero
the suffix. Equality of a same nominal table compares the length and the
present associations, including the holders. The clauses of the wrappers
specify their result relative to these primitives; their proof does not
prove independently that the primitives are faithful to the need.

`TestTables.lean` produces then separately replays a strict proof that
distinguishes `Doublon` from `Pleine`, and a refutation whose read witness
is checked again by the concrete evaluator. These probes check targeted
behaviors; they close none of the six uniquenesses of the witness
[`examples-tables`](examples-tables/Temoin.pdl), which remains indeterminate.

The minimal signatures of read, insertion and removal use
14, 26 and 24 slots respectively. At 32 slots the width is
admitted, without a guarantee of closure. Beyond, the obligations remain
open (`INPUT_LIMIT`, code 2): replay also refuses the `.closed`
justifications, not only the witnesses. A table block interpreted outside the invariant
is a `CERT_REJECTED` with reason `TABLE_WITNESS` (code 3), distinct from an
invalid vector shape (`WITNESS_SHAPE`) and from a disagreement with the evaluator
after decoding. `diff` and `mutations` refuse a library with tables
(`TABLE_COMPARISON_UNSUPPORTED`, code 2).

**No publication.** The proof commands announce
`approval=unchecked publication=NO`. The [OpenSSH reference](INTEGRITY.md)
remains a distinct decision. Neither the certificate nor the approval replaces
the other; neither of the two establishes conformity to the unwritten business need.
