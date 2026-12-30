# 4S — Reading fidelity of three K/2 clauses

Handover for counter-review of 24 December 2026, after the integration of 4L.
Experiment carried out with
the assistance of GitHub Copilot, outside the CLI and packages. Only this document and
[ReadingFidelity4S.lean](tools/ReadingFidelity4S.lean) are added.

## What is established

**Structural agreement observed.** `Snapshot.prepare` reads the three files
[Demo](examples/Demo.pdl), [Stock](examples/Stock.pdl) and
[Policy](examples/Policy.pdl), passes them to the real `parseSource` then to
`build`, and checks the freshness of the sources. The experiment projects the
trees actually obtained into prefix lists of nodes with arity;
it keeps the names, operators, annotations and the order of the children,
not the coordinates of the tokens. It compares the raw tree and the K/2 tree
with an expected value written separately, without an oracle based on the K/2 rendering.

| Clause | Expected value checked |
|---|---|
| MAX-1 — `Demo::maximum::upper` | First postcondition: `result >= a and result >= b`. |
| MAX-2 — `Demo::maximum::member` | Second postcondition: `result = a or result = b`. No other clause or precondition; `a`, `b` and `result` are `I32`. |
| DOM-1 — `Stock::reserve::available` | First precondition: `stock >= 0 and stock < Policy::Limit`, that is `0 <= stock` and `stock < Policy::Limit`. `stock` is the first `I32` parameter; `Policy` is directly imported; `Policy::Limit` is an `I32` constant declared and evaluated at `100`. |

The clauses and their comparisons carry the annotation `Bool`. For the
body of the maximum, the structural check of [4T](NATIVE-LINUX-4T.md) is
run again without editing its term or its expected values. It does not concern the
K/1 maximum of [PROFILE.md](PROFILE.md).

**Validation by the separate reader.** `Proof.Reader.validate` confronts
the typed unit with the parsed tree and the imports. It is called explicitly,
without a search engine or a certificate. The value of `Policy::Limit`
is compared separately with the literal and with the value of `build`: the success
of `Reader.validate` alone does not validate this value. The recomputation of the
constants in `Proof.Semantics.obligations` is not exercised here.

**Derivation checked by the kernel.** `Reads s ty raw typed` requires that
`raw` be the erasure of the annotations of `typed` and that `Typed s ty typed`
be derivable. The rules of the fragment distinguish local `I32` variables,
literals within the signed range, and an `I32` constant binding
associating a directly imported owner, the qualified name
and a value within the range. `>=`, `<` and `=` take two `I32` and
produce a `Bool`; `and` and `or` take two `Bool`. The fragment does not
treat the qualification of an unqualified global name.

`upper_reading`, `member_reading` and `available_reading` derive the three
expected forms in their respective scopes. For DOM-1, the derivation
is parameterized by the `I32` value of the binding: the reference in the tree
does not contain the number. `checkStock` therefore also checks the source
declaration, its typed form and the value of the constant in the built unit.
The link to execution is the comparison of the real projections with
the forms of these derivations. Lean does not demonstrate the result of this
comparison for the files read.

## Counter-tests and limits

| Experimental copy | Observation on `Stock::reserve::available` (DOM-1) |
|---|---|
| Removal of `import Policy;`, without moving the reference, with `Policy.pdl` still present | The real `build` refuses with `IMPORT_REQUIRED` on the reference. The real reader, confronted with this parsed source and the original K/2 tree, refuses at the same site with `READER_MISMATCH`. |
| `Policy::Limit` changes from `100` to `50`, with `Stock.pdl` unchanged byte for byte | `build` and the reader accept the variant under its own identity. The expected value `100` refuses it at the value check; the expected value `50` confirms its reading. The identities of the snapshot and of the subject change, as do the keys of `Policy` and of its importer `Stock`. |
| Admission check for `stock=75, request=1`, without calling the body | Admitted with `100`; with `50`, refusal `PRECONDITION` attributed to `available`. This one-off result does not conclude on general compatibility. |

The variant at `50` is built in a temporary directory deleted
after the trial. The DOM-1 counter-tests do not separately modify
the operator, the order of the operands, the label or the nature of the clause.

**First link not demonstrated:** from the `.pdl` bytes to the trees and the
bindings actually built. The oracle, the projection and its comparisons
constitute here an executable check, not a theorem relating `parseSource`,
`build` or `Reader.validate` to the relation. The semantics of the K/2
evaluator, the check of budgets and the link to native code are not demonstrated.
The tools and the observed host remain assumed correct. No conclusion
on the execution or the uniqueness of the library is delivered.

## Redo on Ubuntu x86-64 / WSL 2

Host observed: Ubuntu x86-64 under WSL 2, with GCC, binutils, glibc and
Python 3. Lean 4.37.1 and Lake
`5.0.0-src+6be762c`, revision `6be762c4573d467cf3159beda61a8e74cc269a36`,
were already present. Start from a local Git archive of the candidacy
(`git archive --format=tar HEAD`), extracted on the Linux file
system into a new directory without `.lake`. From its root, open an
isolated subshell in which to execute the replay commands, without
installation or elevation:

```bash
unshare --user --map-current-user --net bash
```

In the subshell:

```bash
set -euo pipefail
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
uname -srmo
lean --version
lean --githash
lake --version
lake --no-cache --rehash build +Pendula.Proof.Reader
lake --no-cache env lean -DwarningAsError=true tools/ReadingFidelity4S.lean
lake --no-cache env lean -DwarningAsError=true --run tools/ReadingFidelity4S.lean
lake --no-cache env lean -DwarningAsError=true --run tools/MaximumTransfer4T.lean
sha256sum tools/{ReadingFidelity4S,MaximumTransfer4T}.lean examples/{Demo,Stock,Policy}.pdl \
  Pendula/{Compiler,Snapshot,Proof/Reader}.lean
```

The four Lake commands returned **0** on this host: build of the
reader, 4S compilation, 4S execution (including the two counter-tests)
and 4T re-execution. `#print axioms` reports **no axiom** for the
three 4S derivations. For 4T, `signed_preserves` still depends on
`propext`, and its two counter-test theorems have no reported axiom
dependency. An empty list does not turn a local
derivation into a certificate or into a verification of the front end.

| Value of `Policy::Limit` | Snapshot SHA-256 | K/2 subject SHA-256 |
|---|---|---|
| 100 | `7b235ab6f6e1b8cc4ac8b21179637f070151583c84c2eb2eedf73a562ac7bd5e` | `ac328eb0c88ecafb5b845ca0a13d8a979bb0ce0dce646fa7d4b5f8a2f4d0efe0` |
| 50 | `1a9e6203ca6be28758b35b264c8f40129b92244f30fd429d259ef81134a91883` | `4e7217e61686457fcaaaec7354863e7f873960b17af6015cd72fed0e114ad6e7` |

| File in the Linux copy | SHA-256 |
|---|---|
| `tools/ReadingFidelity4S.lean` | `4f03d1ac98eebfb168782889383af5815582a934808e8ec6be5ce9754b22eabd` |
| `tools/MaximumTransfer4T.lean` | `afad1fa79dff3a54beec55285cd365a1045b19eca0869ad186a9f81e3f524305` |
| `examples/Demo.pdl` | `ad901c14334076dde07977914e8e8fa9cff4a28ac121543dd73ec36db394398f` |
| `examples/Stock.pdl` | `ec19acfa2db3f9fe29e073be9240ec4efde81100e28279dfd524fd35c3bde390` |
| `examples/Policy.pdl` | `618ea187ef5d2a88c630b63477cab2a62ee066f2e0e93e4bc7e24d8ac13b7129` |
| `Pendula/Compiler.lean` | `dddc0ec0ba6292e6c8b1e4702c86cd110c5b299bf55c95e58c722b4a6994e25c` |
| `Pendula/Snapshot.lean` | `b742d59fe7c6f4965c09bbc549020eae24ddcff66edb32bf4e1922100e556e8b` |
| `Pendula/Proof/Reader.lean` | `ffcdd067bdb87409e8af7c4e984fabddd23ffdacd2dd6531a95412c0545dea5a` |

These hashes are local marks, not an external reference or a
signature. No `.pcert` was produced or replayed, no OpenSSH check
and no Windows or native Linux trial was carried out. No J1 qualification,
R6 acceptance, final J4 assessment or publication. Stop for counter-review.
