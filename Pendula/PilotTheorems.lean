import Pendula.PilotClosure
import Pendula.PilotWitness

/-!
The three theorems of K/2 about `pilotUnit`, the program that runs, with no
hypothesis left over. Their statements are in `PilotSoundness.lean`.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- An accepted obligation is strict. -/
theorem pilotSound : PilotSound :=
  pilotSound_of_links decisionLink Witness.witnessLink closureLink

/-- Every fact that `pilotCheck` returns with is true, strict or not. -/
theorem pilotFacts : PilotFacts :=
  pilotFacts_of_links Witness.witnessLink closureLink

/-! ### From one obligation to the whole report -/

open Lean Elab Term in
/-- The private `explain` of `ReplayCore.lean`, which the official checker shares.
It is named from here so that the shared file does not change. -/
local elab "replay_explain%" : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ReplayCore `Pendula.Proof.explain)

open Lean Elab Term Meta in
local elab "replay_unfold% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

/-- A result of `explain` that says `proved` comes from a check that said strict. -/
private def Keeps (strict : Bool) (x : Except String FunctionReport) : Prop :=
  ∀ facts, x = .ok facts → facts.verdict = .proved → strict = true

private theorem keeps_bind {α : Type} {strict : Bool} {a : Except String α}
    {f : α → Except String FunctionReport} (each : ∀ x, Keeps strict (f x)) :
    Keeps strict (a >>= f) := by
  intro facts h
  cases a with
  | error e => cases h
  | ok x => exact each x facts h

private theorem keeps_pure {strict : Bool} {facts : FunctionReport}
    (low : facts.verdict = .proved → strict = true) : Keeps strict (pure facts) := by
  intro _ h
  cases h
  exact low

/-- `explain` answers `proved` only when the check said strict: after the initial
value, it only ever lowers the verdict to `refuted`. -/
private theorem strict_of_explain {unit : UnitK} {o : Obligation} {r : Record} {strict : Bool} :
    Keeps strict (replay_explain% unit o r strict) := by
  rw [(replay_unfold% explain)]
  dsimp only
  repeat' first
    | (with_reducible refine keeps_bind fun _ => ?_)
    | (with_reducible refine keeps_pure ?_)
    | split
  -- What is left is each final report: `refuted`, or the initial value.
  all_goals intro low
  all_goals first
    | assumption
    | cases low

private theorem combine_proved {a b : Verdict} (h : a.combine b = .proved) :
    a = .proved ∧ b = .proved := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem all_proved (reports : List FunctionReport) (start : Verdict)
    (h : reports.foldl (fun acc r => acc.combine r.verdict) start = .proved) :
    ∀ r ∈ reports, r.verdict = .proved := by
  suffices start = .proved ∧ ∀ r ∈ reports, r.verdict = .proved from this.2
  induction reports generalizing start with
  | nil => exact ⟨h, by simp⟩
  | cons first rest ih =>
    obtain ⟨both, others⟩ := ih _ h
    obtain ⟨early, here⟩ := combine_proved both
    exact ⟨early, List.forall_mem_cons.mpr ⟨here, others⟩⟩

/-- A function that is reported `proved` was accepted as strict by the check. -/
private theorem accepted_of_confirm {check : Obligation → Record → Control Bool} {unit : UnitK}
    {o : Obligation} {r : Record} {facts : FunctionReport}
    (h : Returns (confirmWith check unit o r) facts) (proved : facts.verdict = .proved) :
    Returns (check o r) true := by
  unfold confirmWith at h
  have rest : ∀ strict, Returns (check o r) strict →
      Returns (match replay_explain% unit o r.reported strict with
        | .error reason => block "EVALUATOR_DISAGREEMENT" s!"{r.name}: {reason}"
        | .ok facts => pure facts) facts → Returns (check o r) true := by
    intro strict checked done
    split at done
    · exact (Returns.of_throw done).elim
    · rename_i answered
      cases Returns.of_pure done
      cases strict_of_explain _ answered proved
      exact checked
  split at h
  · exact (Returns.of_throw h).elim
  split at h
  · obtain ⟨_, _, h⟩ := Returns.of_bind h
    obtain ⟨strict, checked, h⟩ := Returns.of_bind h
    exact rest strict checked h
  · obtain ⟨strict, checked, h⟩ := Returns.of_bind h
    exact rest strict checked h

/-- A function left unchecked is not `proved`: a `proved` report comes from its check. -/
theorem checked_of_skip {d : Decl Ty} {check : Control FunctionReport} {facts : FunctionReport}
    {changes : List Change} (h : Returns (skipLimited d check changes) facts) (proved : facts.verdict = .proved) :
    Returns check facts := by
  obtain ⟨before, after, h⟩ := h
  refine ⟨before, ?_⟩
  change EST.bind check.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok value =>
      cases h
      exact ⟨_, first⟩
    | error failure =>
      dsimp only at h
      split at h
      · cases h
        cases proved
      · cases h
  · cases h

/-- The loop of `replayWith` confirms every obligation and keeps every report. -/
private theorem confirmed {check : Obligation → Record → Control Bool} {unit : UnitK}
    (tasks : List Obligation) (records : List Record) (done : Array FunctionReport)
    {out : Array FunctionReport × List Record} (enough : tasks.length ≤ records.length)
    (h : Returns (ForIn.forIn tasks (done, records) fun o state =>
      match Std.Stream.next? state.2 with
      | none => pure (ForInStep.done (state.1, state.2))
      | some (r, rest) => do
        let facts ← skipLimited o.decl (confirmWith check unit o r)
        pure (ForInStep.yield (state.1.push facts, rest))) out) :
    (∀ facts ∈ done, facts ∈ out.1) ∧
      ∀ o ∈ tasks, ∃ r facts,
        Returns (skipLimited o.decl (confirmWith check unit o r)) facts ∧ facts ∈ out.1 := by
  induction tasks generalizing records done with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact ⟨fun _ member => member, by simp⟩
  | cons o others ih =>
    cases records with
    | nil => simp at enough
    | cons r rest =>
      rw [List.forIn_cons] at h
      obtain ⟨step, first, h⟩ := Returns.of_bind h
      change Returns (skipLimited o.decl (confirmWith check unit o r) >>= fun facts =>
        pure (ForInStep.yield (done.push facts, rest))) step at first
      obtain ⟨facts, ran, first⟩ := Returns.of_bind first
      cases Returns.of_pure first
      obtain ⟨kept, all⟩ := ih rest (done.push facts) (by simpa using enough) h
      refine ⟨fun x member => kept x (Array.mem_push_of_mem _ member), ?_⟩
      intro o' member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨r, facts, ran, kept _ Array.mem_push_self⟩
      · exact all o' tail

private theorem of_lift_except {α : Type} {result : Except String α} {v : α}
    (h : Returns (liftM (IO.ofExcept result) : Control α) v) : result = .ok v := by
  obtain ⟨before, after, h⟩ := h
  cases result with
  | error e => cases h
  | ok x => cases h; rfl

private theorem of_lift_map {α β : Type} {action : IO α} {f : α → β} {v : β}
    (h : Returns (liftM (action >>= fun x => pure (f x)) : Control β) v) : ∃ x, v = f x := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind (EST.bind action fun x => EST.pure (f x)) (fun y => EST.pure (Except.ok y))
    before = _ at h
  unfold EST.bind at h
  cases first : action before with
  | ok x middle =>
    rw [first] at h
    cases h
    exact ⟨x, rfl⟩
  | error e middle =>
    rw [first] at h
    cases h

/-- What a budgeted check returns, the check returned with some budget. -/
theorem returns_budgeted {α : Type} {run : IO.Ref Budget} {check : IO.Ref Budget → Control α}
    {value : α} (h : Returns (budgeted run check) value) :
    ∃ remaining, Returns (check remaining) value := by
  unfold budgeted at h
  obtain ⟨left, _, h⟩ := Returns.of_bind h
  obtain ⟨remaining, _, h⟩ := Returns.of_bind h
  obtain ⟨result, ran, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  refine ⟨remaining, ?_⟩
  cases result with
  | error failure => exact (Returns.of_throw h).elim
  | ok x =>
    cases Returns.of_pure h
    obtain ⟨before, after, ran⟩ := ran
    change EST.bind (check remaining).run _ before = _ at ran
    unfold EST.bind at ran
    split at ran
    · rename_i inner middle first
      cases ran
      exact ⟨_, _, first⟩
    · cases ran

/-- Naming a function changes nothing in what its check returns. -/
theorem returns_naming {α : Type} {met : IO.Ref (List (String × String))} {name : String}
    {check : Control α} {value : α} (h : Returns (naming met name check) value) :
    Returns check value := by
  unfold naming at h
  obtain ⟨result, ran, h⟩ := Returns.of_bind h
  cases result with
  | ok x =>
    cases Returns.of_pure h
    obtain ⟨before, after, ran⟩ := ran
    change EST.bind check.run _ before = _ at ran
    unfold EST.bind at ran
    split at ran
    · rename_i inner middle first
      cases ran
      exact ⟨_, _, first⟩
    · cases ran
  | error failure =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := Returns.of_bind h
    split at h
    · exact (Returns.of_throw h).elim
    split at h
    · obtain ⟨_, _, h⟩ := Returns.of_bind h
      exact (Returns.of_throw h).elim
    · exact (Returns.of_throw h).elim

/-- A `proved` report means that every obligation is strict. -/
theorem pilotVerdict : PilotVerdict := by
  intro f cert report before after ran proved
  have h : Returns (replayWith (preparePilot pilotUnit) f cert) report := ⟨before, after, ran⟩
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
  obtain ⟨⟨run, met⟩, prepared⟩ := of_lift_map (action := (do
    return (← IO.mkRef pilotRunBudget, ← IO.mkRef []) :
    IO (IO.Ref Budget × IO.Ref (List (String × String))))) prepared
  subst prepared
  have enough : tasks.length ≤ cert.records.length := by
    have same := congrArg List.length (eq_of_beq names)
    simp only [List.length_map] at same
    omega
  obtain ⟨_, all⟩ := confirmed tasks cert.records #[] enough loop
  refine ⟨tasks, of_lift_except listed, fun o member => ?_⟩
  obtain ⟨r, facts, ran, kept⟩ := all o member
  have strict : facts.verdict = .proved := by
    unfold Report.verdict at proved
    split at proved
    · cases proved
    · exact all_proved _ _ proved facts (by simpa using kept)
  have accepted := accepted_of_confirm (checked_of_skip ran strict) strict
  obtain ⟨own, checked⟩ := returns_budgeted (returns_naming accepted)
  exact pilotSound o r ⟨own, checked⟩

end Pendula.Proof.Pilot
