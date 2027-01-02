# Pendula — from the `.pdl` file to K/2

`compile` receives one or more files and writes the canonical view of the typed
unit on standard output. `run` first receives the identity `Module::fonction`,
then the files, then `--` and one value per parameter. It evaluates the K tree,
not the source text. Each command starts again from the sources. No verdict
cache, no proof relation between K/1 and K/2. To rebuild a set
of frozen sources rather than the current directory, use the
[commands of batch 1D](INTEGRITY.md).

## Read and write a unit

A UTF-8 file without BOM, LF or CRLF, declares one module. ASCII
identifiers start with a letter or `_`, then accept digits.
`/* ... */` comments separate tokens and do not nest.
Names are case-sensitive; modules that differ only by
case are refused in the same compilation.

Modules are supplied explicitly, in any order. Only direct
imports authorize qualified accesses. The front end sorts the modules
by dependencies, then by name among the available units. An absent,
duplicate or cyclic import is an error. The declarations of a same module are
visible only after their definition. No recursion and no shadowing.
See [Policy](examples/Policy.pdl) and [Stock](examples/Stock.pdl).

```text
module Quota;
import Policy;

const First: I32 = 0;

fn admitted(n: I32) -> Bool
  requires domain: n >= First;
  ensures decision: result = (n < Policy::Limit);
{
  bind below = n < Policy::Limit;
  below
}
```

`const` defines an immutable scalar value computed during compilation.
Parameters are of type `Bool` (`true`, `false`), `I32` (signed decimal
integers from −2,147,483,648 to 2,147,483,647) or of a declared `record` type.
`bind` introduces a local value,
with a deduced type, visible in the rest of the expression. Arguments are
evaluated from left to right. The two branches of an `if` have the same type and
only the selected branch is evaluated.

A return `Result<I32, Limit, Invalid>` authorizes `ok` with an I32 payload,
or `error(Limit)` and `error(Invalid)` without payload. The first parameter of
`Result` may also be `Bool` or a record. In this fragment, the constructors take
their type from the declared return of the function. `case` first requires
`ok(bind nom)`, then one branch for each reason, only once. The bound
name exists only in the success branch. See [Demo](examples/Demo.pdl).

## 2A — immutable records

```text
module Depot;
record Ligne { quantite: I32, active: Bool }
record Stock { disponible: I32, reservee: Ligne }

fn quantite(s: Stock) -> I32
  ensures exacte: result = s.reservee.quantite;
{
  s.reservee.quantite
}
```

Place the `record` declarations after the imports and before `const` and `fn`.
A module may declare only types. `record` is contextual at this
position. A type has at least one named field, without duplicate, of type `I32`,
`Bool` or an already defined record. Use `Module::Nom` for a type
of another directly imported module. Forward references and cycles
are refused. A type name cannot shadow another declaration of the
module. The expanded schema is limited to 64 nodes (records and
leaves, root included). The budget of the proofs is distinct.

Build a value with `Ligne { active: true, quantite: 2 }`. Give
all the fields exactly once, with no additional field. The expressions
are evaluated from left to right in the written order, before any projection.
The values are then stored in the order of declaration. The dot
selects a field and binds before the operators. Literals, projections,
`=` and `!=` can be used in the body and the contracts. Equality compares
all the fields recursively **between values of a same named type**.
Two distinct declarations of the same shape are not interchangeable.

In `run`, pass one closed literal per argument, for example
`'Depot::Stock{disponible:10,reservee:Depot::Ligne{quantite:2,active:true}}'`.
The values of the fields are literals, not expressions to execute.
The rendering uses the qualified names and the order of declaration. `Result`
remains a return type, not a field or a parameter. No assignment,
shared state, transition, invariant or collection in 2A.

## 2E — immutable tables of capacity 2

```text
module Temoin;
record Paire { quantite: I32, titulaire: I32 }
table T[2] of Paire;

fn vide() -> T { table_empty[T] }
fn lire(t: T, k: I32) -> Result<Paire, Absent>
  ensures exacte: result = table_get[t, k];
{ table_get[t, k] }
fn inserer(t: T, k: I32, q: I32, h: I32) -> Result<T, Doublon, Pleine>
{ table_insert[t, k, q, h] }
fn retirer(t: T, k: I32) -> Result<T, Absent>
{ table_remove[t, k] }
```

The `table` declarations follow the imports and the records and
precede the constants and the functions. Only the token `2` is admitted.
The payload is an already declared nominal record, with exactly
`quantite: I32` then `titulaire: I32`. Access from outside the module is qualified
and requires a direct import. A table is admitted as a parameter, return,
local binding or payload of `Result`, but not as a record field,
as the payload of another table or as the type of a constant. `table`, `of` and the
names of the four primitives remain contextual: only square brackets
introduce a primitive in an expression.

A read distinguishes an absent key from a pair `(0,0)`. Insertion
overwrites nothing and checks the duplicate before the capacity. Removing a
present key frees a place. A refusal is a `Result.error` without payload;
the input table never changes. The primitives are pure and can be used
in the clauses and the body, not in the constants. Arguments
are evaluated from left to right. Equality requires the same nominal type and
compares the associations, holder included; no order between tables
is defined.

`run` accepts closed arguments such as `Temoin::T[-1:(0,0),1:(2,7)]`
or `Temoin::T[]`, with the exact qualified name. The three numbers are decimal
I32. The input is normalized by signed order of the keys; duplicate,
excess, expression or trailing comma are refused. There is no literal
of a populated table in the source. The shared budget remains 100,000 visits:
the primitives and equality also count the entries inspected, compared
or written. `EVAL_LIMIT` is distinct from a business refusal.

A table declaration, even unused, selects the `2E.1` capture
and the `1.3` JSON for the library. The K/2 rendering adds the table
declarations after the records; the JSON values expose only the
entries present. Without a table, the historical profiles are kept.
The `2.3` proof profile belongs to the independent reader: compilation,
execution and capture establish no proof. `diff` and `mutations`
refuse libraries with tables; signed references are not
activated for this profile. No connection to the stock is made.

## Vectors and bounded iteration

`Vec[I32]` is a list of at most 8192 `I32` values, indexed from 0.
`vec[1, 2]` builds one, `vec_length[v]` counts its items,
`vec_get[v, i]` reads one, and `vec_push[v, x]` and `vec_set[v, i, x]`
return a new vector: none changes `v`. An index outside the vector and a
vector that is too large are errors. Vectors cannot be compared with
`=` or `!=`. On the command line of `run`, an argument is written
`vec[1,2]`.

`iterate[count, initial, index, state, step]` starts with `state` equal
to `initial`, evaluates `step` once for each `index` from 0 to
`count - 1`, each time taking the result as the new `state`, and returns
the last one. A negative `count` is an error. The evaluation limit applies.

Vector operations and `iterate` are allowed only in function bodies, not
in clauses or constants. The proof does not support them yet: `prove`,
`diff` and `mutations` answer `P1805` for a library that uses them.

## Contracts and computation

`requires` is a precondition of the call, `ensures` a postcondition. A
clause has a label unique within its function and a `Bool` expression.
`result` is visible only in postconditions. Clauses and constants
cannot call functions. Functions can call the
previously defined operations; each call checks its own clauses.

By decreasing priority: `not`, then `+` and `-` left-associative,
then `=`, `!=`, `<`, `>`, `<=`, `>=`, finally `and`, `or`, `implies`.
A prefix minus sign is admitted only for an integer literal.
Comparisons do not chain. Parenthesize different connectives
and nested implications. `and` and `or` evaluate both sides;
`implies` evaluates the consequence only if the premise is true.

### Long lists of clauses

For `prove`, each `implies` or `if` splits the paths to read in two, so a few
clauses with `implies` can stop at a limit (`SYMBOLIC_LIMIT` or
`BRANCH_LIMIT`). `not`, `and` and `or` do not split them. Write a long list of
clauses `not (a) or b` instead of `a implies b`. With `implies` in place of
`not ... or`, this function stops with `SYMBOLIC_LIMIT`; as written, it is
proved:

```text
module Shipping;
fn price(zone: I32) -> I32
  requires known: zone >= 1 and zone <= 8;
  ensures z1: not (zone = 1) or result = 100;
  ensures z2: not (zone = 2) or result = 200;
  ensures z3: not (zone = 3) or result = 300;
  ensures z4: not (zone = 4) or result = 400;
  ensures z5: not (zone = 5) or result = 500;
  ensures z6: not (zone = 6) or result = 600;
  ensures z7: not (zone = 7) or result = 700;
  ensures z8: not (zone = 8) or result = 800;
{
  if zone = 1 then 100 else if zone = 2 then 200 else if zone = 3 then 300
  else if zone = 4 then 400 else if zone = 5 then 500 else if zone = 6 then 600
  else if zone = 7 then 700 else if zone = 8 then 800 else 0
}
```

The limits still apply to longer lists. Take care with `b`: `or` always
evaluates it, even when `a` is false, so an overflow in `b` then counts.
`x < 2147483647 implies result = x + 1` never computes `x + 1` for the largest
I32, but `not (x < 2147483647) or result = x + 1` does and is refused with
`OVERFLOW`. Compare mathematical integers instead:
`not (x < 2147483647) or as_int(result) = as_int(x) + as_int(1)`.

Each I32 operation evaluated checks its bounds, **even in a contract**.
Overflows are not business errors. `as_int` explicitly converts
I32 into a mathematical integer in the logic only.
There is no implicit numeric conversion.

## Outputs and limits

The view `pendula-k/2 proof=none` shows the types, the resolved global names,
the bodies, the values of the constants and the parenthesized clauses. Local
names are relative to their function and their bindings. Locations
are kept in the tree for diagnostics and omitted from the rendering so that
the path, comments and line endings do not change the view.
This readable format is neither a certificate nor a stable loading format.

An error of reading, resolution, type, precondition, computation
or postcondition produces a non-zero status and a diagnostic on standard
error in text mode. With `--format json`, the [report](DIAGNOSTICS.md)
is written on standard output, even in case of a handled error.
Positions are counted from 1 in characters, tab
included. A business error such as `error(Insufficient)` is on the contrary
a normal return. The evaluator limits each constant computation and each
root call to 100,000 node visits, sub-calls and clauses included.
`EVAL_LIMIT` does not prove that the program diverges.

`compile` types the clauses, but proves neither their consistency, nor their strength,
nor that they are respected for all inputs. `run` checks only the requested call.
[Batch 1E](PROOF.md) treats these properties separately on K/2
snapshots. Quantification over the admitted inputs is implicit there. Neither the
general correctness of the front end nor that of application binaries is established.
