# 2B — projection of a unit transition

[Transitions.pdl](Transitions.pdl) fixes an experimental interface with the
K/2 types and operations of 2A, without new syntax. `Etat` contains the
available amount, the total, the reservation targeted by `id` and the one read for `observe`.
The counters and the two reads must come from the same before state: if
`id = observe`, the two reads are identical. To observe another
identifier, one keeps the same before state, the same target, the same operation and
the same business arguments; only `observe` and the read it designates
change. A and B can be observed in the same call. K/2 does not check
consistency with an underlying state and two independent observations do not
prove global preservation. The projection fixes no storage
capacity.

Quantities are `I32`. Identifiers and holders are encoded in
I32 **for the call**: the same identifier has the same code and two distinct
identifiers compared have different codes. The holder codes are
also collision-free for the holders of the call; they are copied,
neither ordered nor computed. They are neither persistent identities nor a
storage format. `presente` distinguishes an absent reservation; the
removal gives back the form `false, 0, 0`.

`ok(etat)` replaces the before projection with the returned projection.
`error(motif)` brings no replacement state: the caller keeps
their whole state. The reservation decides in the order non-positive quantity,
identifier taken, insufficient stock; when equal to the available amount, it
succeeds. The cancellation restores the quantity read before the call or reports
absence.

The clauses `res_*` and `ann_*` fix the six outcomes and, in case of success,
all the fields of the projection. Their quantity computations use
`as_int`; the body stays in checked I32. The K/2 layout of `reserver`
occupies 12 input slots and 9 per candidate outcome, that is 30 with
two candidates; `annuler` occupies 28 of them. This respects the width bound
of [profile 2.2](../PROOF.md), without guaranteeing its other budgets.

The state rule validated on 23 December 2026 keeps `I32`: the available amount
and the reserved quantities are non-negative, and their exact sum over all
the reservations present does not exceed the total, representable in I32.
It is neither a public precondition nor a new business reason.

For a reservation present, the conditional theorem
`Pendula.Transitions.ann_succes_no_overflow` assumes the available amount and the
targeted quantity non-negative, their sum at most equal to the total and the total
at most equal to `2147483647`. It establishes that the sum is between zero
and the total and that the check `Front.fitsI32` accepts it. The projection does not
see the global sum: it uses this local consequence without
establishing the general validity of the state or its preservation (batch 2C).
Without an added filter, a raw record outside the valid states can
still produce `OVERFLOW`, an evaluation fault and not a business refusal.
No strict 2B verdict is established. The interface stores no collection
or shared state and defines neither a law between calls nor a general frame theorem.

From the root, with the local toolchain configured as in the
[guide](../README.md):

```text
lake --no-cache build +Pendula.Eval +Pendula.Proof.Comparison
lake --no-cache env lean -DwarningAsError=true ProofTransitions.lean
lake --no-cache env lean -DwarningAsError=true --run TestTransitions.lean
lake --no-cache env lean -DwarningAsError=true --run TestRecords.lean
```

Lean must state that the theorem depends on no axiom.
`TestTransitions.lean` checks the six outcomes, including the cancellation that reaches
exactly `2147483647`. It separately checks that `ann_succes` rejects a
candidate outcome that omits the restitution, and that a raw sum out of bounds
gives `OVERFLOW`. `TestRecords.lean` checks the non-regression of the
records of 2A. These trials prove neither the strict profile nor the
general validity of the state.
