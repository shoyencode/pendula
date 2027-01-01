# 4T — Invert the branch of the signed maximum

Local research experiment, outside the CLI, pilot and packages. The subject is
`Demo::maximum` in [Demo.pdl](examples/Demo.pdl), built in K/2.
It is not the K/1 maximum fixed by hand in [PROFILE.md](PROFILE.md).

## What the kernel checks

In [MaximumTransfer4T.lean](tools/MaximumTransfer4T.lean), two `I32`
inputs are integers between `-2147483648` and `2147483647`, bounds
included. A block compares the two inputs then selects one of two
returns, each projecting `a` or `b`. The experiment replaces
`if a >= b then a else b` with `if a < b then b else a`, in signed order.

`select_preserved` separates `a < b` from `b <= a`, equality included: the
guards take opposite paths, but these paths select the
same input. `before_contract` establishes both guarantees on this result:
MAX-1 / `upper` requires `r >= a` **and** `r >= b`, MAX-2 / `member` requires
`r = a` **or** `r = b`. The model checks the clauses in this order and
distinguishes their refusals from a normal return. `signed_preserves` composes these
facts over **all** I32 pairs: both blocks return normally,
with the same value and this value satisfies both clauses.

Lean reports `propext` for the signed proof (the order lemmas on
`Int` of this version, including `Int.le_refl`, depend on it). It is
the propositional extensionality of Lean, not an assumption about
Pendula. The two theorems of the counter-test have no reported axiom
dependency. The K/1 profile of [PROFILE.md](PROFILE.md) refuses
`propext`, and the [K/2](PROOF.md) certificates require an empty list
of axioms. The signed proof of this experiment is admissible by neither of
these two checkers and does not change their rules.

`unsignedAfter` changes only the order of the destination guard. To
interpret the same bits as unsigned, the model adds `2^32` if the
signed value is negative. On `(-1, 2)`, `4294967295 < 2` is false and the
block selects `-1`, instead of `2`. MAX-2 stays true, but MAX-1 is
false and the model refuses the return with `rejectedUpper`.
`unsigned_does_not_preserve` refutes the **same** predicate `Preserves` as
the one proved for the signed variant. "Signed" here refers to the
numerical order and not to a file signature.

## Link to the K/2 witness

The executable reads `examples/Demo.pdl`, calls `parseSource` then `build`,
and requires a single declaration named `Demo::maximum`, non-constant,
with signature `(a : I32, b : I32) -> I32` in this order. It structurally
checks the body and the expressions of the two clauses, nodes,
type annotations, operators, references and order of children included.
It requires exactly the two postconditions `upper` then `member`, without
a precondition. The coordinates of the tokens are not part of this
logical identity. Mutations of the body, the parameters or one of the
clauses are parsed and typed in memory then refused at the corresponding
boundary, without writing the witnesses.

This link is **a check of form**, not a simulation theorem
of the K/2 evaluator. Four trials of `UnitK.run` on the unchanged witness
compare the values with those of the two blocks and with literal expected values.
On `(-1, 2)`, `UnitK.checkPost` separately confirms that the candidate
value `-1` is refused by `Demo::maximum::upper`; this is not
the execution of an unsigned K/2 body.

**First missing link:** prove that the K/2 evaluator, on this
recognized tree, associates with every admitted I32 pair the same normal return and
the same evaluations of clauses as the source block. `evaluate` and
`invoke` are `partial` in [Eval.lean](Pendula/Eval.lean); their
equations are not unfolded here by the kernel. The executed examples
do not discharge this obligation, which is not posed as an axiom.

The transformed block is neither built in K/2, nor produced by the
compiler, nor injected into the pilot. The four refusals do not test
separately a different guard, a reversed order of clauses or
an added precondition. The historical filter of `Demo::maximum` moreover does not admit
`<`: see [NATIVE-LINUX.md](NATIVE-LINUX.md). This proof covers
neither the compiler, nor the budgets of complete calls, nor the C or the ELF,
nor the ABI, calls or loader. It changes neither proof rules,
nor certificates, nor verdicts, and does not open 4L.

## Redo the experiment on Ubuntu x86-64 / WSL 2

In a clean Git copy of the candidate on the Linux file
system, without a pre-existing `.lake`, use the toolchain already present. Execute
the commands in an isolated network space without elevation:

```bash
unshare --user --map-current-user --net bash
set -euo pipefail
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
lean --version
lean --githash
lake --no-cache --rehash build +Pendula.Eval
lake --no-cache env lean -DwarningAsError=true tools/MaximumTransfer4T.lean
lake --no-cache env lean -DwarningAsError=true --run tools/MaximumTransfer4T.lean
```

The first call to `lean` via Lake checks the terms and reports their
axiom dependencies; the second repeats this check and executes the checks of form, the
four comparisons of values and the counter-test. A mismatch makes the
process exit with a non-zero status. These local observations are neither a certificate
replay nor an acceptance. Stop for 4T counter-review.
