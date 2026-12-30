# 2D — reserve then cancel immediately

## SEQ-1: proof in the complete model

On a [valid 2C state](../examples-invariant/README.md), for an absent
identifier and a strictly positive I32 request that fits in the available amount,
`Pendula.StockSequence.seq_1` establishes two mandatory successes. The cancellation
targets the same identifier and receives exactly the state returned by the reservation.
The available amount and the total recover their initial values, the target is
absent again and the observation of **any other identifier** is identical
(absence, or presence with quantity and holder). The order of the list is not
an observation.

The proof reuses the two success branches and composes their frames.
The validity of the intermediate state is deduced from that of the initial state:
available amount and quantities non-negative, exact sum **at most** equal to the I32
total. Slack and reservations present with quantity zero remain possible.
It is not a new call rule: the six outcomes of the 2B contract, their
priority, `Transitions.pdl` and the engine do not change.

| Lean witness | Checked result |
|---|---|
| `s2_observations` | Total 12, available 10, B present for 2 (holder 82). Reserving 3 for A (holder 71) leaves 7, then cancelling A gives back 10. B stays intact, A is absent at the end, as is a third identifier. |
| `s2_missing_restitution` | A disappears, the frame alone is respected and the state stays valid, but the available amount stays at 7 and the sum has decreased: SEQ-1 fails. |
| `s2_changed_holder` | Available amount restored to 10 and sum preserved, but the holder of B changes from 82 to 71: the frame and SEQ-1 fail. |
| `s2_initial_refusal` | For the admissible request of S2, `StockInsuffisant` cannot satisfy SEQ-1: the first success is required, not merely described if it happens. |

## K/2 calls executed, separately

`TestSequence.lean` reads the real `Transitions.pdl`, compiles it and executes
`UnitK.run`. For each observation (the target, B present or an absent
identifier), the test projects **the same before state**. It compares the first success
with the projection of the model after reservation, then passes to the cancellation the
value actually returned by the first call. The second success is compared
with the whole initial projection. Besides S2, the test reserves the whole available amount
at the maximum I32 bound and restores it; B, present with a quantity and a
holder code at zero, must not be confused with an absence.

The chosen codes distinguish the identifiers compared and stay the same
in both calls. The trials use the decoding and the production
budget (100,000 steps per call) for these inputs only. There is neither a
universal proof of the link to the engine nor a strict K/2 verdict; the test does not
store any collection and covers neither interference nor concurrency.

### Internal J2 counter-tests

On S2, the corpus also checks the refusal `res_stock` of the request 11 from
the initial state: the outcome `StockInsuffisant` contains no replacement
state. For the three counter-tests, it observes B and keeps
the nominal oracle from the model. Each variant is built in memory from
the real `Transitions.pdl`, without changing the file. The mutated body is
compiled with the contract intact then with an aligned fixture clause; the
same K/2 call is executed with both contracts at the point of divergence.

| Sequence | Clause | Step | First difference (expected → observed) |
|---|---|---|---|
| `S2-refus-systematique` | `res_succes` | 1, reserve | `issue`: `success` → `StockInsuffisant`; no cancellation |
| `S2-restitution-a-7` | `ann_succes` | 2, cancel | `disponible`: `10` → `7` |
| `S2-titulaire-B-altere` | `ann_succes` | 2, cancel | `observation.titulaire` of B: `82` → `71` |

Each case requires two JSON lines of the **corpus**, not a production CLI
format: `S2_CONTRACT_REJECTED` (`tag=POSTCONDITION`, without an observed
value) then `S2_FIRST_DIFFERENCE` with the clause, the sequence, the step,
the host and the field together with the expected and observed values. The
comparison bears on typed values: the outcome first, then the fields
in the order of the projection (`disponible`, `total`, `cible`,
`observation`), going down into the records. A fault of the engine,
an unexpected difference or an indistinguishable variant makes the test fail.
These observations constitute neither an end-to-end SEQ-1 certificate
nor a J2 acceptance.

## Local check

From the root of a clean copy, with the Lean 4.37.1 toolchain already installed
([guide](../README.md)), use PowerShell or adapt the path
separators under Ubuntu. No application executable to build.

```powershell
lake --no-cache build +Pendula.Eval
lake --no-cache env lean -R examples-invariant '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofStock.olean examples-invariant\ProofStock.lean
lake --no-cache env lean -R examples-sequence '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofSequence.olean examples-sequence\ProofSequence.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofProjection.olean examples-invariant\ProofProjection.lean
lake --no-cache env lean '-DwarningAsError=true' --run TestTransitions.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' examples-sequence\TestSequence.lean
```

Require a zero return at each step, the five 2D declarations without axiom
dependency, `2C K2_DIFFERENTIAL 216 appels` and `2D SEQ-1 K2_COMPOSED 6 séquences`
(12 calls), with the host prefix, as well as the two diagnostics expected
per variant on each of the two hosts. Execution results are not
proofs.
