import Pendula.PilotCauseTheorems

/-!
`ReportCauses` and `VerifyCauses`, proven from `FunctionCauses` along the loop of
`replayWith`.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-! ### The whole report -/

/-- A report of the loop of `replayWith`: a function that was checked, or one left unchecked. -/
def Listed (check : Obligation → Record → Control Bool) (unit : UnitK)
    (tasks : List Obligation) (records : List Record) (facts : FunctionReport) : Prop :=
  (facts.goals = [] ∧ facts.verdict = .indeterminate) ∨
    ∃ o ∈ tasks, ∃ r ∈ records, r.name = o.decl.name.text ∧
      Returns (confirmWith check unit o r) facts

private theorem skipped {d : Decl Ty} {check : Control FunctionReport} {facts : FunctionReport}
    (h : Returns (skipLimited d check) facts) :
    (facts.goals = [] ∧ facts.verdict = .indeterminate) ∨ Returns check facts := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind check.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok value =>
      cases h
      exact .inr ⟨before, _, first⟩
    | error failure =>
      dsimp only at h
      split at h
      · cases h
        exact .inl ⟨rfl, rfl⟩
      · cases h
  · cases h

theorem listed_loop {check : Obligation → Record → Control Bool} {unit : UnitK}
    {allTasks : List Obligation} {allRecords : List Record}
    (tasks : List Obligation) (records : List Record) (done : Array FunctionReport)
    {out : Array FunctionReport × List Record}
    (some_tasks : ∀ o ∈ tasks, o ∈ allTasks) (some_records : ∀ r ∈ records, r ∈ allRecords)
    (aligned : records.map (·.name) = tasks.map (·.decl.name.text))
    (start : ∀ facts ∈ done, Listed check unit allTasks allRecords facts)
    (h : Returns (ForIn.forIn tasks (done, records) fun o state =>
      match Std.Stream.next? state.2 with
      | none => pure (ForInStep.done (state.1, state.2))
      | some (r, rest) => do
        let facts ← skipLimited o.decl (confirmWith check unit o r)
        pure (ForInStep.yield (state.1.push facts, rest))) out) :
    ∀ facts ∈ out.1, Listed check unit allTasks allRecords facts := by
  induction tasks generalizing records done with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact start
  | cons o others ih =>
    cases records with
    | nil => simp at aligned
    | cons r rest =>
      rw [List.forIn_cons] at h
      obtain ⟨step, first, h⟩ := Returns.of_bind h
      change Returns (skipLimited o.decl (confirmWith check unit o r) >>= fun facts =>
        pure (ForInStep.yield (done.push facts, rest))) step at first
      obtain ⟨facts, ran, first⟩ := Returns.of_bind first
      cases Returns.of_pure first
      simp only [List.map_cons, List.cons.injEq] at aligned
      refine ih rest (done.push facts) (fun x member => some_tasks x (.tail _ member))
        (fun x member => some_records x (.tail _ member)) aligned.2 (fun x member => ?_) h
      rcases Array.mem_push.mp member with old | rfl
      · exact start x old
      · exact (skipped ran).imp id fun checked =>
          ⟨o, some_tasks o (.head _), r, some_records r (.head _), aligned.1, checked⟩

private theorem some_refuted (reports : List FunctionReport) (start : Verdict)
    (h : reports.foldl (fun acc r => acc.combine r.verdict) start = .refuted) :
    start = .refuted ∨ ∃ r ∈ reports, r.verdict = .refuted := by
  induction reports generalizing start with
  | nil => exact .inl h
  | cons first rest ih =>
    rcases ih _ h with early | ⟨r, member, refuted⟩
    · have split_ : ∀ a b : Verdict, a.combine b = .refuted → a = .refuted ∨ b = .refuted := by
        intro a b
        cases a <;> cases b <;> intro h <;> first | exact .inl rfl | exact .inr rfl | cases h
      exact (split_ _ _ early).imp id fun here => ⟨first, .head _, here⟩
    · exact .inr ⟨r, .tail _ member, refuted⟩

theorem except_of_lift {α : Type} {result : Except String α} {v : α}
    (h : Returns (liftM (IO.ofExcept result) : Control α) v) : result = .ok v := by
  obtain ⟨before, after, h⟩ := h
  cases result with
  | error e => cases h
  | ok x => cases h; rfl

theorem reportCauses : ReportCauses := by
  intro prepare f cert report h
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
  obtain ⟨check, _, h⟩ := Returns.of_bind h
  obtain ⟨state, loop, h⟩ := Returns.of_bind h
  cases Returns.of_pure h
  have all := listed_loop tasks cert.records #[] (allTasks := tasks) (allRecords := cert.records)
    (fun _ member => member) (fun _ member => member) (eq_of_beq names).symm (by simp) loop
  have caused : ∀ fn ∈ state.1.toList, ∀ x ∈ fn.diagnostics,
      x.issue.tag = "OPEN" ∨ (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
        CausedBy f cert tasks x := by
    intro fn member x found
    rcases all fn (by simpa using member) with unchecked | ⟨o, here, r, there, name, ran⟩
    · exact .inr (.inl unchecked)
    · refine ((functionCauses _ _ _ _ _ ran).2.1 x found).imp id fun cause => .inr ?_
      exact ⟨o, here, r, there, name, name ▸ cause⟩
  refine ⟨tasks, except_of_lift listed, caused, fun refuted => ?_⟩
  unfold Report.verdict at refuted
  split at refuted
  · cases refuted
  rcases some_refuted _ _ refuted with bad | ⟨fn, member, here⟩
  · cases bad
  rcases all fn (by simpa using member) with ⟨_, open_⟩ | ⟨o, there, r, record, name, ran⟩
  · rw [open_] at here
    cases here
  · obtain ⟨x, found, cause⟩ := (functionCauses _ _ _ _ _ ran).2.2 here
    refine ⟨x, ?_, o, there, r, record, name, name ▸ cause⟩
    exact List.mem_flatMap.mpr ⟨fn, member, found⟩

theorem verifyCauses : VerifyCauses := by
  intro prepare pkg cert root report h
  obtain ⟨f, c, _, replayed, described⟩ := verifyWith_replay h
  obtain ⟨tasks, listed, explained⟩ := reportCauses prepare f c report replayed
  rw [described]
  exact ⟨c, tasks, replayed, listed, explained⟩

end Pendula.Proof.Pilot
