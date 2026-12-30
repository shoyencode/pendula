# 1A — K/1 working reference: signed maximum

## Intent and observations

For **every** pair of signed 32-bit integers, return the larger.
No precondition other than the type, no business refusal, no effect.
Each input is a mathematical integer between −2,147,483,648 and 2,147,483,647
inclusive. The first argument is `a`, the second `b`. No conversion to unsigned.

| Identity | Meaning |
|---|---|
| `max-i32`, K/1 | If `b` is less than or equal to `a`, take `a`; otherwise take `b`. |
| MAX-1 | The returned value is an upper bound of each of the two inputs. |
| MAX-2 | The returned value is equal to one of the inputs. |
| `Pendula.expected` | The input type is inhabited and the fixed K program satisfies both clauses on the whole domain. |

The witness of inhabitedness is zero. `eval` is a total Lean function for
this fragment only: a conditional choice and two projections of values. There
is no loop, external call or outcome type without return. This totality
says nothing about the stack or the halting of a physical machine.

| Inputs | Expected | Anomaly to exclude |
|---|---|---|
| 2, 3 | 3 | 99 satisfies MAX-1 but not MAX-2; 2 violates MAX-1. |
| −1, 2 | 2 | Unsigned comparison. |
| −3, −3 | −3 | Forgetting the equality case. |
| 2,147,483,647, −2,147,483,648 | 2,147,483,647 | Comparison by machine subtraction liable to overflow. |

## Inert certificate

`certificates\maximum.pcert` is a compact proof term, written by hand.
Five UTF-8 lines without BOM, of ASCII tokens separated by one space. LF or CRLF,
a single optional trailing break, at most 1,024 bytes. No import,
comment, path to a module, extension or tactic in this format.

1. K/1 subject, operation, comparison and operands of the two branches.
2. Contract version and fixed list of clauses, in the order MAX-1, MAX-2.
3. Rule `split-ge`: two derivations, on the guard and its negation.
4. `then` branch: `refl-a` justifies the first bound, `guard` the second,
   `first` the membership of the result in the pair.
5. `else` branch: `reverse` draws the reverse order from the negation of the guard,
   `refl-b` justifies the second bound and `second` the membership.

`Replay.lean` rebuilds a Lean expression by applying closed
rules. It does not merely compare the tokens with an answer key. It submits
the term to `Environment.addDeclCore` with checking enabled, **against the type
expected by the checker**, independent of the supplied subject. The kernel checks the
applications in each of the branches. The checker then refuses any
axiom dependency reported by `Lean.collectAxioms`, including `sorryAx`
and `propext`. The useful order properties are derived without these axioms.

## Reading the results

| Diagnostic | Interpretation |
|---|---|
| `CHECKED` with the context and status described in the guide | Term accepted for this local K reference only. |
| `K_SUBJECT`, `K_OPERAND`, `CONTRACT_MISMATCH` | Subject or promise outside the profile; no automatic renegotiation. |
| `KERNEL_BRANCH`, `KERNEL_SUBJECT`, `KERNEL_REJECTED` | The kernel does not accept the term proposed for the derivation or the expected root. It is not a refutation of the property. |
| `AXIOMS_FORBIDDEN`, `PROOF_RULE` | Unauthorized axiom dependency or proof rule. |
| `CERT_*`, `PROOF_ROOT`, `PROOF_ARITY`, `PROOF_BRANCH` | Malformed, oversized or incomplete package. |
| `INDETERMINATE_*`, `TOOLCHAIN_MISMATCH` or process error | No exploitable proof: missing term, open goal, version, access or resources. |

`?` is a hole and `solver/1 success` without a derivation is a negative witness.
The checker accepts neither an axiom declaration, a favorable answer
of the solver nor a list of tests as a substitute for a proof.

## What remains trusted

The data reader, the relation `post`, the definition of `eval`, the root
`expected`, the axiom check, the Lean kernel, the library imported
from the distribution, its bootstrapping and the host system remain assumed correct.
An empty list of axioms does not mean that this set is proved.
The checker is independent of the producer, not a second implementation
of the kernel. It does not check the code of an agent: the only contribution accepted from the
producer is the data file.

The profile is a **proposal**. Changing the checker would change the root
of trust. The reference of an official check will have to be authenticated and
kept outside the space accessible to the author. No approval
signature is simulated here. No property of Pendula text, of
compilation, of a PE/ELF image or of native execution is claimed.
