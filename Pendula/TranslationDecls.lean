import Pendula.TranslationStatement
import Pendula.PilotReport

/-!
The declarations that the statements speak about are those of the program, and
what `Translation` would then give a reader of K/2.
-/

set_option autoImplicit false

namespace Pendula.Proof

open System Pendula.Front Pendula.Snapshot

private theorem bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-- A loop that adds to what it has read, element by element, ends with all of it. -/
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
    (l.flatMap fun d => if d.constant then [] else [d]) = l.filter (!·.constant) := by
  induction l with
  | nil => rfl
  | cons d rest ih => cases c : d.constant <;> simp [c, ih]

/-- The declarations of the obligations are the functions of the program themselves, in order,
not only functions with the same names. -/
theorem same_decls (f : Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    tasks.map (·.decl) = f.unit.program.filter (!·.constant) := by
  unfold obligations at h
  obtain ⟨_, _, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨last, loop, h⟩ := bind_ok h
  have collected := forIn_collect loop
    (fun s : List (String × Sym) × Array Obligation => s.2.toList.map (·.decl))
    (fun d : Decl Ty => if d.constant then [] else [d]) ?turn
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
      cases ran
      exact ⟨_, rfl, by simp [constant]⟩
  split at h
  · obtain ⟨_, bad, _⟩ := bind_ok h
    cases bad
  cases h
  simpa [flatMap_kept] using collected

/-- With `Translation`, a `PROVED` answer of K/2's `verify` means that every function of the
snapshot is strict as the evaluator runs it. -/
theorem proved_means (right : Translation) (pkg cert root : FilePath) (report : Report)
    (h : Pilot.Returns (verifyWith (Pilot.preparePilot Pilot.pilotUnit) pkg cert root) report)
    (proved : report.verdict = .proved) :
    ∀ d ∈ report.current.unit.program, d.constant = false →
      SourceStrict report.current.unit d := by
  obtain ⟨tasks, listed, strict⟩ := Pilot.pilotVerified pkg cert root report h proved
  intro d member function
  have here : d ∈ tasks.map (·.decl) := by
    rw [same_decls _ _ listed]
    simp [member, function]
  obtain ⟨o, known, rfl⟩ := List.mem_map.mp here
  exact right _ tasks listed o known (strict o known)

end Pendula.Proof
