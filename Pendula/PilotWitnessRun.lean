import Pendula.PilotWitnessMachine

/-!
`runCircuit`: the loop of the pilot around `KernelCircuit::proceed`. If it answers
`true`, the machine reaches the end of the code with the register at one.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-- The private `circuitBatches` of the pilot, restated. -/
def circuitBatches' (code : List Int) : Array Nat :=
  let (_, sizes) := code.foldr (fun op (next, sizes) =>
    let size := if op < 0 then 1 else min (next + 1) 32
    (size, size :: sizes)) (0, [0])
  sizes.toArray

/-- `runCircuit` of the pilot, restated with the helpers that are visible here. -/
def runCircuit' (unit : UnitK) (code : List Int) (testAtom : Nat → Work Bool) :
    Work Bool := do
  let run ← match prepareValues unit "KernelCircuit::proceed" [.vector code.toArray] with
    | .ok run => pure run
    | .error issue => throw issue.tag
  let batches := circuitBatches' code
  let length := Int.ofNat code.length
  let mut pc : Int := 0
  let mut head : Int := -1
  for _ in [:code.length + 1] do
    let some batch := batches[pc.toNat]? | throw "CIRCUIT_SHAPE"
    let result ← evaluatedWith' (run [.num pc, .num head, .num (Int.ofNat batch)])
    let .success (.record "KernelOpcodes::State"
        [("pc", .num next), ("value", .num value), ("request", .num atom)]) := result
      | throw "CIRCUIT_SHAPE"
    unless pc ≤ next && next ≤ length && (-1 : Int) ≤ value && value ≤ 1 &&
        (-1 : Int) ≤ atom do throw "CIRCUIT_SHAPE"
    if atom >= 0 then
      unless pc < next && value == -1 do throw "CIRCUIT_SHAPE"
      head := if ← testAtom atom.toNat then 1 else 0
    else if next == length then
      unless value >= 0 do throw "CIRCUIT_SHAPE"
      return value == 1
    else
      unless pc < next do throw "CIRCUIT_SHAPE"
      head := value
    pc := next
  throw "CIRCUIT_SHAPE"

theorem runCircuit_eq : runCircuit = runCircuit' := by
  rfl

/-- What the prepared run of `proceed` returns is a call of `proceed`. -/
theorem proceed_call {code : Array Int} {run : List Value → Nat → Except Issue (Value × Nat)}
    (ready : prepareValues pilotUnit "KernelCircuit::proceed" [.vector code] = .ok run)
    {args : List Value} {fuel rest : Nat} {v : Value} (ran : run args fuel = .ok (v, rest)) :
    Fn prt "KernelCircuit::proceed" (.vector code :: args) v := by
  obtain ⟨d, found, call⟩ := prepared_call ready ran
  have same : pilotUnit.program.find?
        (fun d => !d.constant && d.name.text == "KernelCircuit::proceed") =
      pilotUnit.program.find? (fun d => d.name.text == "KernelCircuit::proceed") := by rfl
  exact ⟨d, same ▸ found, call⟩

/-- A loop that may stop early: what each turn keeps holds at the end. -/
theorem forIn_work {α σ : Type} {f : α → σ → Work (ForInStep σ)} {inv done : σ → Prop}
    (turn : ∀ x s budget left r, inv s → (f x s).run budget = .ok (r, left) →
      match r with
      | .yield after => inv after
      | .done after => done after) :
    ∀ (xs : List α) (s out : σ) (budget left : Budget), inv s →
      (forIn xs s f).run budget = .ok (out, left) → inv out ∨ done out := by
  intro xs
  induction xs with
  | nil =>
    intro s out budget left holds h
    rw [List.forIn_nil] at h
    obtain ⟨rfl, _⟩ := run_pure_ok h
    exact .inl holds
  | cons x rest ih =>
    intro s out budget left holds h
    rw [List.forIn_cons] at h
    obtain ⟨r, _, ran, h⟩ := run_bind_ok h
    have kept := turn x s _ _ r holds ran
    cases r with
    | yield after => exact ih after out _ _ kept h
    | done after =>
      obtain ⟨rfl, _⟩ := run_pure_ok h
      exact .inr kept

theorem runCircuit_true {code : List Int} {testAtom : Nat → Work Bool} {ans : Nat → Bool}
    (atoms : ∀ i b budget left, (testAtom i).run budget = .ok (b, left) → b = ans i)
    {budget left : Budget}
    (h : (runCircuit pilotUnit code testAtom).run budget = .ok (true, left)) :
    Reach code.toArray ans (0, -1) (code.length, 1) := by
  rw [runCircuit_eq] at h
  unfold runCircuit' at h
  split at h
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  rename_i run ready
  obtain ⟨run', _, same, h⟩ := run_bind_ok h
  obtain ⟨rfl, _⟩ := run_pure_ok same
  dsimp only at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨out, _, looped, h⟩ := run_bind_ok h
  have end_ := forIn_work
    (inv := fun s => s.1 = none ∧ Reach code.toArray ans (0, -1) (s.2.1, s.2.2))
    (done := fun s => ∃ r, s.1 = some r ∧
      (r = true → Reach code.toArray ans (0, -1) (code.length, 1)))
    (fun _ s budget left r holds ran => by
      obtain ⟨_, pc, head⟩ := s
      obtain ⟨_, reached⟩ := holds
      dsimp only at ran
      split at ran
      rotate_left
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
        exact (run_throw_ok bad).elim
      rename_i batch _
      obtain ⟨result, _, called, ran⟩ := run_bind_ok ran
      obtain ⟨_, _, finished⟩ := evaluatedWith_ok called
      have answer := proceed_call ready finished
      split at ran
      rotate_left
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
        exact (run_throw_ok bad).elim
      rename_i to register asked
      obtain ⟨count, shape, valid⟩ := proceed_spec answer
      have follows := follows_steps (code := code.toArray) (ans := ans)
        (first := (0, -1)) (s := (pc, head, -1)) (.inr (.inl ⟨rfl, reached⟩)) count
      generalize steps code.toArray count (pc, head, -1) = after at shape valid follows
      obtain ⟨p', v', a'⟩ := after
      simp only [stateValue, Value.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.num.injEq,
        true_and, and_true] at shape
      obtain ⟨rfl, rfl, rfl⟩ := shape
      split at ran
      rotate_left
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
        exact (run_throw_ok bad).elim
      rcases follows with invalid | ⟨none_, reaches⟩ | ⟨some_, _, waiting, q, at_, low, full, reaches,
        found⟩
      · exact absurd valid (Int.not_le.mpr invalid)
      · rw [ite_eq_right (by omega : ¬ asked ≥ 0)] at ran
        split at ran
        · rename_i finishing
          split at ran
          rotate_left
          · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
            exact (run_throw_ok bad).elim
          obtain ⟨rfl, _⟩ := run_pure_ok ran
          refine ⟨_, rfl, fun one => ?_⟩
          have ending : to = (code.length : Int) := by simpa using finishing
          have full : register = 1 := by simpa using one
          rwa [ending, full] at reaches
        · split at ran
          rotate_left
          · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
            exact (run_throw_ok bad).elim
          obtain ⟨rfl, _⟩ := run_pure_ok ran
          exact ⟨rfl, reaches⟩
      · rw [ite_eq_left (show asked ≥ 0 from some_)] at ran
        split at ran
        rotate_left
        · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
          exact (run_throw_ok bad).elim
        obtain ⟨value, _, tested, ran⟩ := run_bind_ok ran
        obtain ⟨rfl, _⟩ := run_pure_ok ran
        refine ⟨rfl, .move reaches ?_⟩
        rw [next_at low full found, ite_eq_left (by omega : -1 - asked < 0),
          ite_eq_right (by omega : ¬ ((-1 : Int) ≠ -1 ∨ -1 - asked < -8192))]
        have index : (-1 - (-1 - asked)).toNat = asked.toNat := by congr 1; omega
        rw [index, ← atoms _ _ _ _ tested, at_]
        rfl) _ _ _ _ _ ⟨rfl, .start⟩ looped
  rcases end_ with ⟨still, _⟩ | ⟨r, some_, reaches⟩
  · rw [still] at h
    exact (run_throw_ok h).elim
  · rw [some_] at h
    obtain ⟨rfl, _⟩ := run_pure_ok h
    exact reaches rfl

end Pendula.Proof.Pilot.Witness
