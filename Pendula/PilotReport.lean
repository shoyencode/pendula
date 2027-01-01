import Pendula.PilotTheorems

/-!
The steps of K/2's `verify` around the proven core: the program loaded is
`pilotUnit`, the report returned is the replay of the snapshot it describes, and
no function of that snapshot is left out of the obligations. The files that the
official checker shares are not changed.
-/

set_option autoImplicit false

namespace Pendula.Proof

open System Pendula.Front Pendula.Snapshot

private theorem bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-- A loop whose every turn adds `want x` to what `read` sees in the state. -/
private theorem forIn_collect {α γ σ : Type} {body : α → σ → Except String (ForInStep σ)}
    {l : List α} {s out : σ} (h : forIn l s body = .ok out)
    (read : σ → List γ) (want : α → List γ)
    (turn : ∀ x s step, body x s = .ok step → ∃ s', step = .yield s' ∧ read s' = read s ++ want x) :
    read out = read s ++ l.flatMap want := by
  induction l generalizing s with
  | nil => cases h; simp
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := bind_ok h
    obtain ⟨s', rfl, added⟩ := turn _ _ _ ran
    rw [ih h, added, List.flatMap_cons, List.append_assoc]

private theorem flatMap_kept (l : List (Decl Ty)) :
    (l.flatMap fun d => if d.constant then [] else [d.name.text]) =
      (l.filter (!·.constant)).map (·.name.text) := by
  induction l with
  | nil => rfl
  | cons d rest ih => cases c : d.constant <;> simp [c, ih]

/-- The obligations are those of the functions, all of them, in order. -/
theorem inventory (f : Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    tasks.map (·.decl.name.text) =
      (f.unit.program.filter (!·.constant)).map (·.name.text) := by
  unfold obligations at h
  obtain ⟨_, _, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨last, loop, h⟩ := bind_ok h
  have collected := forIn_collect loop
    (fun s : List (String × Sym) × Array Obligation =>
      s.2.toList.map (·.decl.name.text))
    (fun d : Decl Ty => if d.constant then [] else [d.name.text]) ?turn
  case turn =>
    intro d s step ran
    split at ran
    · rename_i constant
      obtain ⟨⟨trace, work⟩, _, ran⟩ := bind_ok ran
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      split at ran
      rotate_left
      · obtain ⟨_, bad, _⟩ := bind_ok ran
        cases bad
      split at ran
      all_goals
        obtain ⟨v, value, ran⟩ := bind_ok ran
        split at ran
        · cases ran
          exact ⟨_, rfl, by simp [constant]⟩
        · obtain ⟨_, bad, _⟩ := bind_ok ran
          cases bad
    · rename_i constant
      obtain ⟨⟨model, work⟩, _, ran⟩ := bind_ok ran
      split at ran
      · cases ran
        exact ⟨_, rfl, by simp [constant]⟩
      · obtain ⟨_, bad, _⟩ := bind_ok ran
        cases bad
  split at h
  · obtain ⟨_, bad, _⟩ := bind_ok h
    cases bad
  cases h
  simpa [flatMap_kept] using collected

namespace Pilot

/-- The program that `loadPilot` returns is the one the theorems are about. -/
theorem pilotLoaded (unit : UnitK) (h : Returns loadPilot unit) : unit = pilotUnit := by
  unfold loadPilot at h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · exact (Returns.of_throw h).elim
  split at h
  · exact (Returns.of_pure h).symm
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim

/-- A report names, as its current snapshot, the one that was replayed. -/
theorem replayWith_current {prepare : IO (Obligation → Record → Control Bool)} {f : Frozen}
    {cert : Certificate} {report : Report} (h : Returns (replayWith prepare f cert) report) :
    report.current = f := by
  unfold replayWith at h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  cases Returns.of_pure h
  rfl

/-- A handler that only throws again cannot turn a failure into a result. -/
private theorem of_rethrow {α : Type} {action : Control α} {other : Failure → Failure} {v : α}
    (h : Returns (tryCatch action fun failure => do
      let r ← throw (other failure)
      ExceptT.run (pure r)) v) : Returns action v := by
  obtain ⟨before, after, h⟩ := h
  refine ⟨before, ?_⟩
  change EST.bind action.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok x =>
      cases h
      exact ⟨_, first⟩
    | error e => cases h
  · cases h

/-- What `verify` returns is what the replay of the reopened snapshot returned. -/
theorem verifyWith_replay {prepare : IO (Obligation → Record → Control Bool)}
    {pkg cert root : FilePath} {report : Report}
    (h : Returns (verifyWith prepare pkg cert root) report) :
    ∃ f c, Returns (liftM (reopen pkg)) f ∧ Returns (replayWith prepare f c) report ∧
      report.current = f := by
  unfold verifyWith at h
  obtain ⟨f, opened, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  obtain ⟨early, caught, h⟩ := Returns.of_bind h
  have inner := of_rethrow caught
  obtain ⟨text, _, inner⟩ := Returns.of_bind inner
  split at inner
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind inner
    exact (Returns.of_throw bad).elim
  rename_i c _
  obtain ⟨found, replayed, inner⟩ := Returns.of_bind inner
  obtain ⟨_, _, inner⟩ := Returns.of_bind inner
  split at inner
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind inner
    exact (Returns.of_throw bad).elim
  obtain ⟨_, _, inner⟩ := Returns.of_bind inner
  cases Returns.of_pure inner
  cases Returns.of_pure h
  exact ⟨f, c, opened, replayed, replayWith_current replayed⟩

/-- The promise made to the user, from `verifyWith`: a `proved` report means that
every obligation of the snapshot it describes is strict. The command around it
(options, the refusal of long numbers, printing, the exit code) is not covered. -/
theorem pilotVerified (pkg cert root : FilePath) (report : Report)
    (h : Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report)
    (proved : report.verdict = .proved) :
    ∃ tasks, obligations report.current = .ok tasks ∧ ∀ o ∈ tasks, o.model.Strict := by
  obtain ⟨f, c, _, ⟨before, after, ran⟩, described⟩ := verifyWith_replay h
  rw [described]
  exact pilotVerdict f c report before after ran proved

end Pilot
end Pendula.Proof
