# Pendula 1F: read a verdict and compare two versions

**One check, two levels of detail, two formats.** The display changes
neither the certificate nor the rules. Messages and correction leads are
deterministic. No connection and no AI is required. An AI may explain
an error or propose a change; it can neither validate a proof
nor approve the new rules.

## Verify a library

After the [local build](README.md), replace `pendula` with
`lake env lean --run Main.lean` under Windows, or with `.lake/build/bin/pendula`
under Ubuntu. For the independent reader, replace **`pendula verify`**
with `lake env lean --run Verify.lean`. Use a trusted installation.

```text
pendula verify SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --verbose SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --format json SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --verbose --format json --lang en SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
```

`--lang fr` and `--format text` are the default values. Options are
placed after the command, before the `--` separator of the arguments of `run`.
`prove` accepts the same options but requires the three paths, including a
**new** output file.

### Explicit selection without arguments

To be able to type `pendula verify`, create `pendula.verify.json` in the
checker's current directory. Example for an unchanged copy of the initial
package of batch 1E:

```json
{
  "snapshot": "7b235ab6f6e1b8cc4ac8b21179637f070151583c84c2eb2eedf73a562ac7bd5e.pds",
  "certificate": "original-ubuntu.pcert",
  "sources": "examples"
}
```

Use the names actually produced by `snapshot` and `prove`. The three
paths are relative to the current directory, without going up with `..`. No other
field, no command, no path to a kernel or an authority. The three
explicit arguments **replace** this selection; a partial list is
refused. There is neither a search in the parents nor a choice of the most
recent file. The selector is read again before the result is displayed. It does not
constitute an approval. Keep it outside the flat folder of `.pdl` sources.

```text
pendula verify
pendula verify --verbose
pendula verify --format json
pendula verify --verbose --format json
```

### Example: understand `P1001`

In [Demo](examples/Demo.pdl), `incrementOrKeep` satisfies `monotone`.
For `n = 0`, the answers 0 and 1 are nevertheless both allowed.
The diagnostic underlines the name of the clause, gives the values and suggests
specifying the cases. **This is not a violation of `monotone`.** It is
the additional requirement of a single result that fails. Compare with
[Precise](examples-precise/Precise.pdl), without changing the initial oracle.

The expert detail shows the typed body, the preconditions, postconditions,
constants and resolved imports. The natural variables `v0`, `v1`, etc.
encode the parameters then two blocks of candidate results. Nested
fields are named by their path (`s.lecture.valeur`), followed by
the tag if the return is a `Result`. The definition of each `gN` is
local to its obligation: a common subexpression is printed only
once. `exists` asks for a witness; `forall … not` excludes all
counterexamples. The trust assumptions are distinct from the axioms.
See [the exact scope of the theorems](PROOF.md).

## Reports for agents and tools

`--format json` writes **one JSON object** on standard output, including
in case of a handled error. [Schemas 1.0, 1.1 and 1.3](diagnostics.schema.json), JSON Schema
2020-12. Never determine the result by parsing a translated sentence.

- Format 1.1 extends the proof or comparison reports involving
  a record with `records` and `baselineRecords` (null outside a comparison).
  Fields are listed in the declared order. A composite value, including
  in `observedResult` or a witness, has the form
  `{"kind":"record","type":"Mesures::Lecture","fields":{"valeur":7,"valide":true}}`.
  Nested values follow the same rule. The simple outputs of
  `run` remain text in `result`. Scalar reports remain in 1.0.
- **Active 2E profile:** a rebuilt library
  containing at least one table declaration, even imported or unused,
  selects JSON 1.3, the `2E.1` capture and the `2.3` certificate.
  The JSON provides `tables`, for example
  `[{"name":"Temoin::T","capacity":2,"payload":"Temoin::Paire"}]`.
  A value is
  `{"kind":"table","type":"Temoin::T","entries":[{"key":-1,"quantite":0,"titulaire":0}]}`;
  an empty table has `entries:[]`. `run` also returns its structured results
  in `result`, including `ok` and `error`; the diagnostic witnesses and
  candidates use the same representation. `functions[].slots` gives
  the total width; this field is not added to the 1.0 or 1.1 reports.
  Entries are ordered
  by signed key, distinct and limited to two; the schema checks the form
  and the bounds, not the order or the uniqueness of the keys. It does not validate a
  certificate or the invariants of its vector of naturals.
- The choice of profile depends on the rebuilt sources, not on a supplied
  certificate. An error preceding the identification of the profile keeps the generic
  envelope. After reopening a table capture, `prove` keeps
  the 1.3 envelope, `tables` and `snapshotProfile` in case of a failure of freshness,
  of search, of size check, of writing or of final replay.
  `SYMBOLIC_LIMIT` gives code 2 and the reason `SYMBOLIC_LIMIT`, without
  writing a certificate. `1.2` stays reserved for J1-EXP+ and is not accepted here. The
  historical formats do not change. `diff` and `mutations` involving a
  table are explicitly refused with code 2, without a comparison verdict.
  A proof limit, notably beyond 32 slots, is
  indeterminate; at 32, passing the filter does not guarantee closure.
  `reference` and `check` refuse libraries with tables: the approval
  format does not yet bind their declarations. `check` reads again and
  rebuilds the capture before any access to the authority. If both the capture and
  the authority are unavailable or invalid, the capture error
  therefore precedes the authority error, even for the historical path.
  This refusal constitutes
  neither a proof nor an approval.
- `command`, `status`, `exitCode`, `host`, `target`, `publication` identify
  the operation. For `verify` and `prove`: 0 `PROVED`, 1 `REFUTED`, 2
  `INDETERMINATE`, 3 `CERT_REJECTED`. A rejected certificate does not refute
  the program. A mere compile or evaluation command never gives
  `PROVED`. For `run`, `EVAL_LIMIT` is `INDETERMINATE` (code 2)
  with a library with tables and stays `ERROR` (code 1) on the historical
  path.
- Checked reports specify `scope`, `snapshot`, `subject`, `profile`,
  `compilation`, `tests`, `approval`, `functions` and `coverage`. Coverage
  separates presence of clauses, domain, execution, definedness and uniqueness. Do
  not add up categories that overlap. `tests=NOT_RUN` is
  normal for the replay of a proof: it is not a test run.
- `diagnostics` contains the codes, the category, the severity, `function`
  (root), `owner` (declaration concerned), `clause`, the other relevant
  labels, the location, the reason, the witness and the suggestion. For
  a call, distinguish the site of the fault from the declaration of the clause.
  If a postcondition fails, `observedResult` states the value computed
  by `owner`. It is distinct from the answers allowed by the contract.
  If several clauses are involved, `clause` may be null: consult
  `clauses` rather than arbitrarily designating a faulty clause.
- `counterexample` is null without a witness. Numeric and boolean values
  stay typed. Business outcomes have the forms `{"kind":"ok","value":7}`
  or `{"kind":"error","reason":"Insufficient"}`. `allowedResults` is not
  ordered by preference; `candidate`, `before` and `after` are filled in only
  when they apply.
- `--verbose` adds the quantified obligations, the variables, `assumptions`,
  `axioms`, `budgets`, the Lean version and the capture profile. The mention
  `proof=none` of **`snapshotProfile`** describes the capture before proof, not the
  decision of `verify`.

Square brackets are now recognized by the lexer. In a historical source
that was already invalid, an isolated bracket may therefore give `SYNTAX` rather
than `LEX_CHAR` (same code `P1505`).

**Editor and MCP integration.** Lines and columns start at 1, the end
is exclusive, a column counts one Unicode character. With the frozen text,
the offsets `rawByteStart/End` and `normalizedByteStart/End` count UTF-8
bytes from 0, before and after CRLF → LF normalization. For LSP, convert
into the negotiated position encoding, after checking the identity of the
document. For an MCP reader, expose only reports already produced,
read-only, without opening the paths contained in the diagnostics. The
servers themselves are outside the batch.

| Codes | Interpretation |
|---|---|
| P1001–P1006 | Non-unique result, empty domain, contradiction, no outcome or undefined pre/postcondition. |
| P1101–P1103 | Call outside the precondition, violated guarantee, I32 computation out of range. |
| P1201–P1204 | Open obligation or limit, replay disagreement, invalid certificate, toolchain not found. |
| P1301–P1303 | Stale subject, divergent package or unavailable approval. |
| P1401–P1402 | Invalid file selection or arguments. |
| P1501–P1506 | Typing, declarations, resolution, error reasons, missing source or module. |
| P1601–P1607 | Unknown type, empty record, duplicate, absent or unknown field, invalid projection or schema too large. |
| P1701–P1705 | Table capacity other than 2, wrong table payload, table or primitive not allowed here, invalid table argument, or refused comparison of libraries with tables. |
| P1801–P1805 | Index outside a vector, negative iteration count, vector too large, vector operation or `iterate` where it is not allowed, or not yet supported by the proof. |
| P1900 | Technical error without a more specific diagnostic. |
| P2001–P2006 | Reduced domain, weakened guarantee, interface change, incomplete prerequisites, reverse difference or behavior change. |

An agent must check the version, the status of the process and that of the
document, the command, the identities and the scope. A stream that is absent, truncated,
incompatible or stale never allows announcing a success. Neither the JSON
nor a generated explanation substitutes for a `.pcert`.

## Compare two versions and study a mutation

```text
pendula diff OLD.pds NEW.pds --verbose
pendula mutations OLD.pds MUTANT_DIR --format json
```

`compare` stays reserved for the freshness of a package against the sources.
`diff` compares two closed snapshots. `mutations` examines **a supplied
variation** in a separate `.pdl` directory, without writing into the reference.
Both commands recompute the obligations and check their
justifications in memory. They produce neither an approval nor a distribution
certificate.

For each function of the reference, the qualified name, the names and types
of the parameters and the return type must match. A removal or a
change of signature is reported separately. Additions and changed imports, constants,
values and clauses appear in `changes`. `sourceVersion`
specifies on which side to read a position.

A change of the schema of a type appears as a `record` change.
A change of layout, even nested, breaks the signature concerned:
the slots of the two versions can no longer be likened. Comparisons
with records carry the profile `K/2:pure-total-comparison/2`.

**Comparison prerequisites (correction 1G-A01).** For each pure function
with the same signature, `diff` and `mutations` check on both sides: inhabited
domain, total execution and defined postconditions. Uniqueness of the result
is not a comparison prerequisite. A checked refutation prevails
over an open question, whichever the side. Without a refutation, a
limit or a missing justification gives `INDETERMINATE` (code 2).

For example, if the reference exceeds the branch limit and the
new function returns 1 instead of the promised 0, both commands return
`REFUTED` (code 1), `PREREQUISITE_REFUTED`. The report keeps `P1201`
with `BRANCH_LIMIT` on the `baseline` side and `P1102` with the witness on the `current` side.
It refutes a prerequisite, **not the compatibility of the contracts**. The function
is counted only once: its clauses and obligations are those of the decisive
side (the reference in case of a tie). Each diagnostic carries its own version,
« Version de référence » or « Version proposée » in text mode.

When the prerequisites are established, for the domains `P` and guarantees
`Q` of the old and the new version:

| Obligation | Counterexample sought |
|---|---|
| COMP-1 | A call admitted before, but no longer now. Reducing the bound 100 to 50 notably excludes 75. |
| COMP-2 | A formerly admitted input and an answer allowed by the new guarantee, but forbidden by the old one. |

`diff` establishes preservation in the old → new direction. A weak contract
can be preserved: this result **does not mean** that it satisfies the strict
profile. It covers neither ABI, nor automatic reuse of client proofs, nor
arbitrary uses of public constants. Added functions are not
in the `baseline-functions` denominator.

`mutations` adds the reverse implications and a comparison of the results
on the common domain. `EQUIVALENT` requires the five checks. A difference
of contract (`CONTRACT_BREAKING` or `CONTRACT_CHANGED`) is distinct from an
allowed variation of body (`DIFFERENT_ALLOWED`) or an excluded one
(`DIFFERENT_EXCLUDED`). The other cases are reported separately: incomparable
signature, refuted prerequisite, `COMPILE_ERROR`, `PROOF_NOT_FOUND` or `LIMIT`.
A limit or a build error is never a proof of difference.
A comparison in progress can distinguish `ELIMINATION_LIMIT` (budget of the
bound computation) from `NO_DERIVATION` (no justification). Replay alone
does not run the search again: faced with an open goal, it reports the limits
that can be reconstructed or the absence of justification, without guessing why the
producer stopped. One case differs in the report of `prove`: `SPLIT_BUDGET`
says that the split of a function was not tried because too much work had
already been thrown away on these sources, and that the function may be proved in
a smaller source folder. It is said only of a function that the split left out
could have proved: not of a refuted one, nor of one with a question that the
search could not settle. `verify` on the same certificate says `BRANCH_LIMIT`.
Codes 0, 1, 2 and 3 refer to the check **requested**: preservation
for `diff`, equivalence for `mutations`. No correction rate is deduced from them.
