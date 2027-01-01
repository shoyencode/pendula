import Pendula.PilotCommand

/-!
K/2's limit for each call. It was 100,000 visits, which refused answers that the official
checker accepts. A call above the new limit is still refused.
-/

open Pendula.Proof Pendula.Proof.Pilot

private def large : Nat := 2 ^ 60 - 1

private def answer {α : Type} [ToString α] (work : Work α) : String :=
  match work.run {} with
  | .ok (value, _) => toString value
  | .error reason => reason

private def expect (name got wanted : String) : IO Unit :=
  unless got == wanted do throw <| IO.userError s!"CALL_LIMIT {name}: {got}, expected {wanted}"

-- The widest branch: 96 rows, small numbers. 4294967295 + x + y < x + y is false.
#eval do
  let rows : Formula.Branch := List.replicate 96 ⟨⟨4294967295, [1, 1]⟩, ⟨0, [1, 1]⟩⟩
  expect "96 rows" (answer (closeBranch pilotUnit rows
    (List.replicate 64 4 ++ List.replicate 32 0))) "true"

-- 32 coefficients of 200 bits: a large number that the official checker accepts.
#eval do
  let f : Formula := .test ⟨⟨0, List.replicate 2 (2 ^ 200)⟩, Lin.const 0⟩
  expect "200 bits" (answer (checkWitness pilotUnit f 2 [4294967295, 4294967295])) "false"

-- Still a refusal above the limit, never an answer.
#eval do
  let f : Formula := .test ⟨⟨0, List.replicate maxSlots large⟩, Lin.const 0⟩
  expect "above" (answer (checkWitness pilotUnit f maxSlots
    (List.replicate maxSlots 4294967295))) "EVAL_LIMIT"
