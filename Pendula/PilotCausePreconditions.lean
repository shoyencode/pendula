import Pendula.PilotCauses

/-!
`ExecutionPreconditions` and `PostPreconditions`, proven from the evaluator alone:
nothing here speaks about the model. The evaluator's private reading of arguments
is named from here, so that its file does not change.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "eval_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- If a computation fails, and what follows its first step can only succeed or fail the same
way, so does the computation with that other follow-up. -/
private theorem same_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {g : α → Except ε Unit} {e : ε} (h : (x >>= f) = .error e)
    (next : ∀ a, f a = .error e → g a = .ok () ∨ g a = .error e) :
    (x >>= g) = .ok () ∨ (x >>= g) = .error e := by
  cases x with
  | error e' => cases h; exact .inr rfl
  | ok a => exact next a h

private theorem error_of_map {ε α β : Type} {x : Except ε α} {f : α → β} {e : ε}
    (h : (x >>= fun a => .ok (f a)) = .error e) : x = .error e := by
  cases x with
  | error e' => cases h; rfl
  | ok a => cases h

private theorem candidate_error (unit : UnitK) (d : Decl Ty) (args : List String) (y : Value)
    (e : Issue) (h : unit.checkCandidate d args (some y) = .error e) :
    unit.checkCandidate d args none = .ok () ∨ unit.checkCandidate d args none = .error e := by
  unfold UnitK.checkCandidate at h ⊢
  exact same_error h fun _ h => same_error h fun _ _ => .inl rfl

private theorem run_error (unit : UnitK) (d : Decl Ty) (name : String) (args : List String)
    (e : Issue) (found : unit.program.find? (fun x => !x.constant && x.name.text == name) = some d)
    (h : unit.run name args = .error e) :
    unit.checkCandidate d args none = .ok () ∨ unit.checkCandidate d args none = .error e := by
  unfold UnitK.run UnitK.runWithFuel UnitK.prepareRun at h
  rw [found] at h
  have h := error_of_map h
  have nothingFixed : (eval_private% arguments)
      {d with params := d.params.take ([] : List String).length} [] = .ok [] := by rfl
  dsimp only at h
  rw [nothingFixed] at h
  change ((eval_private% arguments) d args >>= fun values =>
    (invoke ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩ 100000 d.name d values).run
      100000) = _ at h
  unfold UnitK.checkCandidate
  refine same_error h fun values h => ?_
  rw [invoke] at h
  exact same_error h fun _ _ => .inl rfl

theorem executionPreconditions : ExecutionPreconditions := by
  intro unit name d r f found cause
  obtain ⟨_, _, w, _, observed, _, shown, _, ran, _⟩ := cause
  exact ⟨w, observed, shown, ran, run_error _ _ _ _ _ found ran⟩

theorem postPreconditions : PostPreconditions := by
  intro unit d r f cause
  obtain ⟨_, _, w, y, _, observed, _, shown, _, _, ran, _⟩ := cause
  exact ⟨w, y, observed, shown, ran, candidate_error _ _ _ _ _ ran⟩

end Pendula.Proof.Pilot
