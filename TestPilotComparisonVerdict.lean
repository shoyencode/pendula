import Lean
import Pendula.PilotComparisonVerdict

/-!
The theorems about the final verdict of K/2's `diff` and `mutations`. The statement
is spelled out, so that a weaker one does not pass, and rests on the three standard
axioms only.
-/

open Lean Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Pilot
  Pendula.Proof.Comparison Pendula.PilotCommand

example : ∀ (old current : Frozen) (mutation : Bool) (report : Report),
    Returns (analyzeWith (pilotChecks pilotUnit) old current mutation) report →
    report.verdict = .proved →
    ∃ before after, obligations old = .ok before ∧ obligations current = .ok after ∧
      ∀ a ∈ before, ∃ b ∈ after, a.decl.name.text = b.decl.name.text ∧
        (a.model.InhabitedDomain ∧ a.model.Correct ∧ a.model.Defined) ∧
        (b.model.InhabitedDomain ∧ b.model.Correct ∧ b.model.Defined) ∧
        (lostDomain a.model b.model).Empty ∧ (lostGuarantee a.model b.model).Empty ∧
        (mutation = true →
          (lostDomain b.model a.model).Empty ∧ (lostGuarantee b.model a.model).Empty) := by
  intro old current mutation report ran proved
  obtain ⟨before, after, first, second, all⟩ :=
    pilotComparisonVerdict old current mutation report ran proved
  refine ⟨before, after, first, second, fun a member => ?_⟩
  obtain ⟨b, inside, name, _, known, domain, guarantee, reverse⟩ := all a member
  exact ⟨b, inside, name, known a (.inl rfl), known b (.inr rfl), domain, guarantee,
    fun yes => ⟨(reverse yes).1, (reverse yes).2.1⟩⟩

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``pilotComparisonEvidence, ``pilotComparisonVerdict] do
    let extra := (← collectAxioms name).filter (!allowed.contains ·)
    unless extra.isEmpty do throwError "{name} rests on {extra.toList}"
