import Pendula.PilotRun
import Pendula.PilotSoundness

/-!
The first of the three links of K/2 is proven: `DecisionLink`, for the program
that runs, `pilotUnit`. `WitnessLink` and `ClosureLink` are **not** proven, so
K/2 is still not proven sound.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- What `NoyauDecision::strict` of `pilotUnit` is: the conjunction of its four
arguments. The positions and types in the literal are left to Lean. -/
private theorem strict_shape :
    ∃ d, pilotUnit.program.find?
        (fun d => !d.constant && d.name.text == "NoyauDecision::" ++ "strict") = some d ∧
      d.params.map (·.1.text) = ["domaine", "execution", "definition", "unicite"] ∧
      ∃ t₁ t₂ t₃ t₄ t₅ t₆ t₇ y₁ y₂ y₃ y₄ y₅ y₆ y₇,
        d.body = .node t₁ y₁ (.binary "and")
          [.node t₂ y₂ (.binary "and")
            [.node t₃ y₃ (.binary "and")
              [.node t₄ y₄ (.ref "domaine") [], .node t₅ y₅ (.ref "execution") []],
              .node t₆ y₆ (.ref "definition") []],
            .node t₇ y₇ (.ref "unicite") []] :=
  ⟨_, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

private theorem and_node {rt : Runtime} {depth s s' : Nat} {locals : Values} {t : Token} {ty : Ty}
    {l r : K} {v : Value}
    (h : (evaluate rt depth locals (.node t ty (.binary "and") [l, r])).run s = .ok (v, s')) :
    ∃ x y, (∃ m m', (evaluate rt depth locals l).run m = .ok (.truth x, m')) ∧
      (∃ m m', (evaluate rt depth locals r).run m = .ok (.truth y, m')) ∧ v = .truth (x && y) := by
  obtain ⟨_, _, _, left, h⟩ := eval_binary h
  rcases h with ⟨impossible, _⟩ | ⟨_, _, _, right, applied⟩
  · exact absurd impossible (by decide)
  · obtain ⟨x, y, rfl, rfl, result⟩ := binary_and applied
    exact ⟨x, y, ⟨_, _, left⟩, ⟨_, _, right⟩, result⟩

/-- **`DecisionLink`**: the pilot answers "strict" only if all four facts hold. -/
theorem decisionLink : DecisionLink pilotUnit := by
  intro a b c d budget left h
  unfold decision at h
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  have answered : answer = .truth true := by
    split at h
    · rw [(run_pure_ok h).1]
    · exact (run_throw_ok h).elim
  subst answered
  obtain ⟨decl, _, _, found, ran⟩ := called_ok ran
  obtain ⟨decl', found', names, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ := strict_shape
  cases found.symm.trans found'
  obtain ⟨_, ⟨_, _, body⟩, _⟩ := invoke_ok ran
  rw [names, shape] at body
  obtain ⟨x₃, x₄, ⟨_, _, h₃⟩, ⟨_, _, h₄⟩, e₁⟩ := and_node body
  obtain ⟨x₂, x, ⟨_, _, h₂⟩, ⟨_, _, hx⟩, e₂⟩ := and_node h₃
  obtain ⟨x₀, x₁, ⟨_, _, h₀⟩, ⟨_, _, h₁⟩, e₃⟩ := and_node h₂
  have r₀ := eval_ref h₀
  have r₁ := eval_ref h₁
  have r₂ := eval_ref hx
  have r₃ := eval_ref h₄
  simp [List.lookup] at r₀ r₁ r₂ r₃ e₁ e₂ e₃
  subst r₀ r₁ r₂ r₃ e₂ e₃
  simpa [and_assoc] using e₁

/-- What remains for soundness: the two links that are not proven. -/
theorem pilotSound_of_remaining_links (witness : WitnessLink pilotUnit)
    (closure : ClosureLink pilotUnit) : PilotSound :=
  pilotSound_of_links decisionLink witness closure

end Pendula.Proof.Pilot
