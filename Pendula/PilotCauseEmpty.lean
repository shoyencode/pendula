import Pendula.PilotCauseReport

/-!
`PilotEmptyCauses` and `PilotVerifyEmpty`, proven: K/2's facts about a record,
carried to the findings of the report of `verify`.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-! ### K/2's claims that something is empty -/

/-- K/2 returns on a record with an alternative only if the goal of that alternative exists. -/
private theorem alternative_goal {o : Obligation} {r : Record} {strict : Bool}
    {remaining : IO.Ref Budget} (h : Returns (pilotCheck pilotUnit remaining o r) strict)
    {v : Assignment} (violated : r.violation = .witness v) {e : Evidence}
    (given : r.alternative = some e) : ∃ q, o.alternative r.violation = some q := by
  cases shape : o.alternative r.violation with
  | some q => exact ⟨q, rfl⟩
  | none =>
    exfalso
    unfold pilotCheck at h
    dsimp only at h
    split at h
    · cases hd : r.domain <;> rw [hd] at h <;> dsimp only at h <;>
        first | exact not_block_of (Returns.of_bind h).choose_spec.1 | skip
      rw [violated] at h
      exact not_block_of (Returns.of_bind h).choose_spec.1
    · split at h
      rotate_left
      · obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact not_block_of bad
      obtain ⟨_, _, h⟩ := Returns.of_bind h
      rw [shape, given] at h
      dsimp only at h
      obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact Returns.of_throw bad
where
  not_block_of {α : Type} {tag detail : String} {value : α}
      (h : Returns (block (α := α) tag detail) value) : False :=
    Returns.of_throw h

theorem pilotEmptyCauses : PilotEmptyCauses := by
  intro o r strict ⟨remaining, h⟩ f
  obtain ⟨_, domain, _, _, _, _, _, _, alternative⟩ :=
    pilotFacts o r strict ⟨remaining, h⟩
  refine ⟨fun cause => domain cause.2.2.2, fun cause => ?_⟩
  obtain ⟨_, v, _, e, violated, given, closed, _⟩ := cause
  obtain ⟨q, goal⟩ := alternative_goal h violated given
  exact ⟨q, goal, (alternative q e goal given).empty closed⟩

/-! ### From the report to the check -/

private theorem checked_of_confirm {check : Obligation → Record → Control Bool} {unit : UnitK}
    {o : Obligation} {r : Record} {facts : FunctionReport}
    (h : Returns (confirmWith check unit o r) facts) : ∃ strict, Returns (check o r) strict := by
  unfold confirmWith at h
  split at h
  · exact (Returns.of_throw h).elim
  split at h
  · obtain ⟨_, _, h⟩ := Returns.of_bind h
    obtain ⟨strict, ran, _⟩ := Returns.of_bind h
    exact ⟨strict, ran⟩
  · obtain ⟨strict, ran, _⟩ := Returns.of_bind h
    exact ⟨strict, ran⟩

/-- The check that `preparePilot` gives is `pilotCheck` with a budget. -/
private theorem checked_by_pilot {check : Obligation → Record → Control Bool}
    (h : Returns (liftM (preparePilot pilotUnit) : Control _) check) {o : Obligation} {r : Record}
    {strict : Bool} (ran : Returns (check o r) strict) :
    ∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict := by
  have shape : ∃ run met, check = fun (o : Obligation) (r : Record) =>
      naming met o.decl.name.text <| budgeted run fun remaining =>
        pilotCheck pilotUnit remaining o r := by
    obtain ⟨before, after, h⟩ := h
    unfold preparePilot at h
    change EST.bind (EST.bind (do return (← IO.mkRef pilotRunBudget, ← IO.mkRef []) :
      IO (IO.Ref Budget × IO.Ref (List (String × String)))) fun x => EST.pure _)
      (fun y => EST.pure (Except.ok y)) before = _ at h
    unfold EST.bind at h
    split at h
    · rename_i first
      split at first
      · cases first
        cases h
        exact ⟨_, _, rfl⟩
      · cases first
    · cases h
  obtain ⟨run, met, rfl⟩ := shape
  exact returns_budgeted (returns_naming ran)

theorem pilotVerifyEmpty : PilotVerifyEmpty := by
  intro pkg cert root report h
  obtain ⟨f, c, _, h, described⟩ := verifyWith_replay h
  rw [described]
  unfold replayWith at h
  dsimp only at h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨subject, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨tasks, listed, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  rename_i names
  obtain ⟨check, prepared, h⟩ := Returns.of_bind h
  obtain ⟨state, loop, h⟩ := Returns.of_bind h
  cases Returns.of_pure h
  have all := listed_loop tasks c.records #[] (allTasks := tasks) (allRecords := c.records)
    (fun _ member => member) (fun _ member => member) (eq_of_beq names).symm (by simp) loop
  refine ⟨tasks, except_of_lift listed, fun fn member => ?_⟩
  rcases all fn (by simpa using member) with unchecked | ⟨o, here, r, _, _, ran⟩
  · exact .inl unchecked
  obtain ⟨sameDecl, causes, _⟩ := functionCauses _ _ _ _ _ ran
  refine .inr ⟨o, here, sameDecl.symm, fun x found => ?_⟩
  obtain ⟨strict, checked⟩ := checked_of_confirm ran
  have empty := pilotEmptyCauses o r strict (checked_by_pilot prepared checked) x
  have cause := causes x found
  -- The obligation of a finding says which of the five causes it can have.
  refine ⟨fun goal tag => ?_, fun goal tag => ?_⟩
  · rcases cause with openGoal | k | k | k | k | k
    · rw [tag] at openGoal; exact absurd openGoal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · exact empty.1 k
    · rw [k.1] at goal; exact absurd goal (by decide)
  · rcases cause with openGoal | k | k | k | k | k
    · exact absurd openGoal tag
    · rw [k.1] at goal; exact absurd goal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · rw [k.1] at goal; exact absurd goal (by decide)
    · obtain ⟨q, exists_, none_⟩ := empty.2 k
      obtain ⟨_, v, w, _, violated, _, _, shown, shows_, _⟩ := k
      exact ⟨v, w, q, shown, shows_, violated ▸ exists_, none_⟩

end Pendula.Proof.Pilot
