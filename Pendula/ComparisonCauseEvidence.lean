import Pendula.ComparisonCauses

/-!
`ComparedEvidenceCauses`, proven. The private definitions of the shared comparison
are named from here, so that its file does not change.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

local elab "comparison_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ComparisonCore
    (`Pendula.Proof.Comparison ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof.Comparison

open Pendula.Front Pendula.Proof Pendula.Proof.Pilot

private theorem not_block {α : Type} {tag detail : String} {value : α} :
    ¬Returns (block tag detail : Control α) value := fun h => by
  unfold block at h
  exact Returns.of_throw h

/-! ### One comparison -/

/-- What one comparison answers: a finding that shows inputs says something true of them, and
`refuted` comes with such a finding. -/
private def Answer (says : Finding → Prop) (r : Goal × Option Finding × Verdict) : Prop :=
  (∀ f, r.2.1 = some f → f.witness = none ∨ says f) ∧
    (r.2.2 = .refuted → ∃ f, r.2.1 = some f ∧ says f)

private theorem evidence_answer {check : Nat → Formula → Evidence → Control Unit} {id : String}
    {a b : Obligation} {before after : UnitK} {q : Formula} {found : Evidence × Option String}
    {r : Goal × Option Finding × Verdict}
    (h : Returns ((comparison_private% evidence) check id a b before after q found) r) :
    Answer (Shown id before a.decl after b.decl) r := by
  rw [(comparison_unfolded% evidence)] at h
  obtain ⟨answer, reason⟩ := found
  dsimp only at h
  split at h
  · cases Returns.of_pure h
    refine ⟨fun f same => ?_, fun low => by cases low⟩
    cases same
    refine .inl ?_
    unfold openGoal clauseFinding functionFinding
    dsimp only
    split <;> rfl
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · cases Returns.of_pure h
    exact ⟨fun f same => (nomatch same), fun low => by cases low⟩
  rename_i v
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i w _
  have done : ∀ (witness : Witness) (site : Option Token),
      (if id = "BEHAVIOR" then
        ∃ x y, before.run a.decl.name.text witness.args = .ok x ∧
          after.run b.decl.name.text witness.args = .ok y ∧ (x == y) = false ∧
          witness.before = some x ∧ witness.after = some y
      else if id = "COMP-1" ∨ id = "REVERSE-1" then
        Narrows before a.decl after b.decl witness.args
      else Weakens before a.decl after b.decl witness) →
      ∀ (goal : Goal) (baseline : Bool) (location : Option Token) (clauses : List Token),
        Answer (Shown id before a.decl after b.decl) (goal, some {
          issue := {tag := id, owner := some b.decl.name.text, location, clause := site}
          operation := some b.decl.name.text, obligation := some id, witness := some witness
          clauses, baseline }, .refuted) := by
    intro witness site holds goal baseline location clauses
    have shown : Shown id before a.decl after b.decl {
        issue := {tag := id, owner := some b.decl.name.text, location, clause := site}
        operation := some b.decl.name.text, obligation := some id, witness := some witness
        clauses, baseline } := ⟨rfl, rfl, witness, rfl, holds⟩
    exact ⟨fun f same => by cases same; exact .inr shown, fun _ => ⟨_, rfl, shown⟩⟩
  split at h
  · rename_i behavior
    have name : id = "BEHAVIOR" := by simpa using behavior
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i x first
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i y second
    split at h
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i differ
    cases Returns.of_pure h
    refine done _ _ ?_ _ _ _ _
    rw [ite_eq_left name]
    exact ⟨x, y, first, second, by simpa using differ, rfl, rfl⟩
  rename_i notBehavior
  have name : id ≠ "BEHAVIOR" := by simpa using notBehavior
  split at h
  · rename_i domain
    have kind : id = "COMP-1" ∨ id = "REVERSE-1" := by simpa using domain
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i accepted
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i e refused
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i tag
    cases Returns.of_pure h
    refine done _ _ ?_ _ _ _ _
    rw [ite_eq_right name, ite_eq_left kind]
    exact ⟨accepted, e, refused, by simpa using tag⟩
  rename_i notDomain
  have kind : ¬(id = "COMP-1" ∨ id = "REVERSE-1") := by simpa using notDomain
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i y _
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i allowed
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i e refused
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i tag
  cases Returns.of_pure h
  refine done _ _ ?_ _ _ _ _
  rw [ite_eq_right name, ite_eq_right kind]
  exact ⟨y, rfl, allowed, e, refused, by simpa using tag⟩

theorem comparedEvidenceCauses : ComparedEvidenceCauses :=
  fun _ _ _ _ _ _ _ _ _ h => evidence_answer h

end Pendula.Proof.Comparison
