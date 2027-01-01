# 2C — invariant and frame of a transition

This first Lean demonstrator models **one complete state and a single call**.
It extends neither the [2B projection](../examples-transitions/README.md), nor the
Pendula language, nor the format of K/2 certificates.
[Batch 2D](../examples-sequence/README.md) reuses this model to compose
a reservation and its immediate cancellation.

## Assumptions and results

The mathematical state contains the available amount, the total and a finite list of the
reservations present. Keys are unique in it so that an observation
designates a single reservation and each reservation is counted only
once. Any identifier may be absent; there is no fixed
capacity. The order of the entries is not a business observation. Only equality
of identifiers is necessary; the holders are explicit data.

The available amount, the total and the quantities present are represented by
naturals in the model, because they are non-negative in every valid state.
`State.Valid` requires that the total be within the I32 range and that `State.used`,
the exact sum of the available amount and of all the quantities present, be
**at most** the total. Thus the available amount and each quantity present
are themselves within the I32 range (`availableBound`, `reservationBound`).
A signed request stays of Lean type `Int32` and is converted into a natural
only after the positivity check. A reservation present with quantity
zero is allowed by the state rule, even if `reserve` does not create it.

| Clause of the model | Statement checked |
|---|---|
| `res_preserves`, `ann_preserves` | Under `State.Valid` before the call, the effective state after the call stays valid and keeps exactly `State.used`. The total and the observation of **any** other identifier are preserved, whether it is absent or present with its quantity and holder. |
| `res_succes`, `ann_succes` | The reservation creates the target with the exact quantity and the holder received, deducting exactly this quantity from the available amount. The cancellation erases the target, restores the quantity read before the call and leaves the available amount at most equal to the total. |
| `holder_mutation`, `missing_restitution` | Changing only the holder not targeted keeps validity and the sum but violates the frame. Omitting a restitution can keep validity and the frame while changing the sum. |

A refusal is an error without a replacement state: `after` returns exactly
the input state. The examples check the six outcomes, the priorities
quantity → identifier → stock, the equality of request and available amount, the presence at
quantity zero and the restitution at the upper I32 bound. The case beyond
this bound is an invalid state, not a business refusal. `State.Valid` is an
assumption of the theorems, not a new input check of the engine.

## Local check

From the root, with the isolated Lean 4.37.1 already installed (see the
[guide](../README.md)):

| Host | Command |
|---|---|
| Windows x64 | `lean -DElab.async=false -DwarningAsError=true --run examples-invariant\ProofStock.lean` |
| Ubuntu x64 under WSL 2 | `lean -DElab.async=false -DwarningAsError=true --run examples-invariant/ProofStock.lean` |

Require a zero return, the eight declarations announced without axiom
dependency, and the line `2C MODEL_ONLY` prefixed by the host. No object of the
project, package or application executable is required.

## Correspondence with the 2B projection

[ProofProjection.lean](ProofProjection.lean) builds the
`Front.Value` values of the same before state and of the same target/observer pair.
Changing the observer changes neither the abstract state, nor the target, nor the
business arguments. The two identifier codes compared must be
distinct if the identifiers are (`View.noCollision`); no global
injection is required. The I32 codes of the holders are
copied, with the same encoding before/after and for the holder given to the
reservation. The model does not deduce the identity of a holder from its code.
Absence is encoded by `false, 0, 0`; a zero quantity with
`presente: true` is not an absence.

| Theorems (`Pendula.StockProjection`) | Conclusion |
|---|---|
| `projection_fits` | The available amount, the total and the quantity of any reservation present in a valid state pass the real check `Front.fitsI32`. |
| `res_quantite`, `res_identifiant`, `res_stock`, `ann_absente` | For the guards indicated by the 2B clauses, the abstract outcome projects exactly onto the expected reason, without a replacement state; `after` keeps the complete state. |
| `res_succes`, `ann_succes` | In the success branches, the projection of the abstract state after the call has all the expected fields: exact available amount (subtraction or restitution), total unchanged, target created or erased, observation equal to the new target or left unchanged. The result of the computation passes `Front.fitsI32`, deduced from `State.Valid`, without an additional bound on the call. |

### Local check of the projection and of the 2B file

Build the Lean modules, without an executable target. From the root:

```powershell
lake --no-cache build +Pendula.Eval
lake --no-cache env lean -R examples-invariant '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofStock.olean examples-invariant\ProofStock.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' examples-invariant\ProofProjection.lean
```

Under Ubuntu, replace the path separators with `/`. Require a zero
return, the seven theorems without axioms and `2C K2_DIFFERENTIAL 216 appels`. The
`#eval` reads the UTF-8 bytes of `Transitions.pdl`, calls `parseSource` then
`Front.build`, and passes **this unit** to `UnitK.run`. The textual inputs
of the engine are produced from the projection and the encoded arguments; the
outputs are compared with the `Front.Value` values of the abstract result, not
with the translated text. The corpus includes the six outcomes, the priorities, the
target as observer or another identifier present or absent, a
zero available amount, a state with slack, a reservation present with quantity
zero and the restitution at the maximum. `UnitK.run` uses the argument
reader, the body and the clauses of the CLI command `run`, with the
production budget of 100,000 steps.

### Boundary of the proof

The seven theorems bear on the projections and the arithmetic check,
**not on a universal equality with `UnitK.run`**. No copied
Lean AST is used as a proof of the file. The corpus does link
the bytes read to the executed AST, but it proves neither the fidelity of reading
and compilation, nor the decoding of the projected arguments over the whole
domain, nor the success of the evaluation and of the clauses within the budget for
all calls. For a universal correspondence, it remains to relate the
semantics of the K code read to the six projection equations, then to the result
of the real evaluator, including its checks and its budget.

In `Pendula/Eval.lean`, `UnitK.run` calls `invoke`, which is a
`private partial def` like `evaluate` and `checkClauses`: their
executable bodies are not reduction equations of the kernel. To isolate
the obstacle without the reader, pass this probe to `lake --no-cache env lean
--stdin` after the build. The `#eval` gives `true`, but the process
returns 1 with an expected failure of `rfl` on the concrete call:

```lean
import Pendula.Eval
open Pendula.Front

def probe : UnitK :=
  let t : Token := .mk "" 1 1 "probe"
  let ty := Ty.outcome .i32 ["Absent"]
  let d : Decl Ty := .mk t false [] ty [] (.node t ty (.failure "Absent") [])
  .mk [d] [] []

#eval match probe.run "probe" [] with
  | .ok (.failure "Absent") => true
  | _ => false

example : probe.run "probe" [] = .ok (.failure "Absent") := rfl
```

This boundary does not refute the transitions. It requires a separate
decision to make the executed semantics accessible to the proof. No
strict K/2 verdict, certificate, change of scope or result on a
binary is claimed.
