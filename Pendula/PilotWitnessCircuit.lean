import Pendula.PilotWitnessBase

/-!
The circuit of the pilot, `NoyauCircuit`, against a small machine on the same
code: each successful `avancer` follows the machine.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

def etat (pc val atom : Int) : Value :=
  .record "NoyauOpcodes::Etat" [("pc", .num pc), ("valeur", .num val), ("demande", .num atom)]

/-- The state of the circuit: position, register and requested atom. -/
abbrev State := Int × Int × Int

def bad : State := (-1, -1, -1)

/-- What `NoyauCircuit::pas` computes. -/
def step (code : Array Int) : State → State
  | (pc, val, atom) =>
    if pc < 0 ∨ pc = code.size ∨ 0 ≤ atom then (pc, val, atom)
    else match code[pc.toNat]? with
      | none => (pc, val, atom)
      | some op =>
        if op < 0 then
          if val ≠ -1 ∨ op < -8192 then bad else (pc + 1, -1, -1 - op)
        else if op < 2 then
          if val ≠ -1 then bad else (pc + 1, op, -1)
        else if val = -1 then bad
        else if op = 2 then (pc + 1, 1 - val, -1)
        else if 16388 < op then bad
        else
          let destination := if op < 8196 then pc + (op - 3) else pc + (op - 8196)
          if destination ≤ pc ∨ (code.size : Int) < destination then bad
          else if (op < 8196 ∧ val = 0) ∨ (8196 ≤ op ∧ val = 1) then (destination, val, -1)
          else (pc + 1, -1, -1)

theorem invalide_spec {v : Value} (h : Fn prt "NoyauCircuit::invalide" [] v) : v = etat (-1) (-1) (-1) := by
  open_fn h "NoyauCircuit::invalide"
  exact h

theorem indiceAtome_spec {code : Int} {v : Value}
    (h : Fn prt "NoyauOpcodes::indiceAtome" [.num code] v) : v = .num (-1 - code) := by
  open_fn h "NoyauOpcodes::indiceAtome"
  exact h

theorem demande_spec {pc code : Int} {v : Value}
    (h : Fn prt "NoyauOpcodes::demande" [.num pc, .num code] v) :
    v = etat (pc + 1) (-1) (-1 - code) := by
  open_fn h "NoyauOpcodes::demande"
  obtain ⟨_, ⟨_, ⟨_, ⟨_, atom, rfl⟩, rfl⟩, rfl⟩, _, ordered, rfl⟩ := h
  cases indiceAtome_spec atom
  simp [List.lookup] at ordered
  subst ordered
  rfl

theorem pile_spec {pc code val : Int} {v : Value}
    (h : Fn prt "NoyauOpcodes::pile" [.num pc, .num code, .num val] v) :
    v = etat (pc + 1) (if code = 2 then 1 - val else code) (-1) := by
  open_fn h "NoyauOpcodes::pile"
  obtain ⟨_, ⟨_, ⟨x, chosen, rfl⟩, rfl⟩, _, ordered, rfl⟩ := h
  have value : x = .num (if code = 2 then 1 - val else code) := by
    rcases chosen with ⟨two, rfl⟩ | ⟨other, rfl⟩
    · rw [ite_eq_left two]
    · rw [ite_eq_right other]
  subst value
  simp [List.lookup] at ordered
  subst ordered
  rfl

theorem cible_spec {pc code : Int} {v : Value}
    (h : Fn prt "NoyauOpcodes::cible" [.num pc, .num code] v) :
    v = .num (if code < 8196 then pc + (code - 3) else pc + (code - 8196)) := by
  open_fn h "NoyauOpcodes::cible"
  rcases h with ⟨low, rfl⟩ | ⟨high, rfl⟩
  · rw [ite_eq_left low]
  · rw [ite_eq_right (by omega : ¬ code < 8196)]

theorem saute_spec {code val : Int} {v : Value}
    (h : Fn prt "NoyauOpcodes::saute" [.num code, .num val] v) :
    v = .truth (decide ((code < 8196 ∧ val = 0) ∨ (8196 ≤ code ∧ val = 1))) := by
  open_fn h "NoyauOpcodes::saute"
  obtain ⟨x, first, y, second, both⟩ := h
  have hx : x = .truth (decide (code < 8196 ∧ val = 0)) := by
    rcases first with ⟨high, ⟨zero, rfl⟩ | ⟨zero, rfl⟩⟩ | ⟨low, ⟨zero, rfl⟩ | ⟨zero, rfl⟩⟩ <;>
      congr 1 <;> symm <;> simp <;> omega
  have hy : y = .truth (decide (8196 ≤ code ∧ val = 1)) := by
    rcases second with ⟨low, ⟨one, rfl⟩ | ⟨one, rfl⟩⟩ | ⟨high, ⟨one, rfl⟩ | ⟨one, rfl⟩⟩ <;>
      congr 1 <;> symm <;> simp <;> omega
  subst hx hy
  rw [Bool.decide_or]
  rcases both with ⟨a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ | ⟨a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ <;>
    injection a with a <;> injection b with b <;> rw [a, b] <;> rfl

theorem branche_spec {pc destination val length : Int} {taken : Bool} {v : Value}
    (h : Fn prt "NoyauOpcodes::branche"
      [.num pc, .num destination, .num val, .num length, .truth taken] v) :
    v = if destination ≤ pc ∨ length < destination then etat (-1) (-1) (-1)
      else if taken then etat destination val (-1) else etat (pc + 1) (-1) (-1) := by
  open_fn h "NoyauOpcodes::branche"
  rcases h with ⟨out, rfl⟩ | ⟨above, within, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [ite_eq_left (by omega : destination ≤ pc ∨ length < destination)]
    rfl
  · rw [ite_eq_right (by omega : ¬ (destination ≤ pc ∨ length < destination))]
    rfl
  · rw [ite_eq_right (by omega : ¬ (destination ≤ pc ∨ length < destination))]
    rfl

theorem pas_spec {code : Array Int} {pc val atom : Int} {v : Value}
    (h : Fn prt "NoyauCircuit::pas" [.vector code, etat pc val atom] v) :
    v = etat (step code (pc, val, atom)).1 (step code (pc, val, atom)).2.1
      (step code (pc, val, atom)).2.2 := by
  unfold etat at h
  open_fn h "NoyauCircuit::pas"
  unfold step
  by_cases stopped : pc < 0 ∨ pc = code.size ∨ 0 ≤ atom
  · dsimp only
    rw [ite_eq_left stopped]
    rcases h with ⟨_, rfl⟩ | ⟨⟨x, guard, rfl, _⟩, _⟩
    · rfl
    · exfalso
      have inside : 0 ≤ pc ∧ pc ≠ code.size := by
        rcases guard with ⟨low, ⟨other, _⟩ | ⟨_, bad⟩⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩
        · exact ⟨low, other⟩
        all_goals cases bad
      rcases stopped with low | full | asked
      · exact absurd inside.1 (Int.not_le.mpr low)
      · exact inside.2 full
      · omega
  dsimp only
  rw [ite_eq_right stopped]
  rcases h with ⟨⟨x, guard, final⟩, _⟩ | ⟨_, _, x, ⟨op, found, rfl⟩, h⟩
  · exfalso
    rcases final with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · omega
    · rcases guard with ⟨_, ⟨_, bad⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
      all_goals first | omega | (cases bad)
  rw [found]
  dsimp only
  simp only [Value.num.injEq, exists_eq_left', forall_eq'] at h
  rcases h with ⟨negative, h⟩ | ⟨nonneg, h⟩
  · rw [ite_eq_left negative]
    rcases h with ⟨⟨y, rfl, test⟩, stuck⟩ | ⟨known, rfl, asked⟩
    · have invalid : val ≠ -1 ∨ op < -8192 := by
        rcases test with ⟨_, yes⟩ | ⟨other, _⟩
        · injection yes with yes
          exact .inr (by simpa using yes)
        · exact .inl other
      rw [ite_eq_left invalid, invalide_spec stuck]
      rfl
    · rw [ite_eq_right (by omega : ¬ ((-1 : Int) ≠ -1 ∨ op < -8192)), demande_spec asked]
  rw [ite_eq_right (by omega : ¬ op < 0)]
  rcases h with ⟨small, h⟩ | ⟨large, h⟩
  · rw [ite_eq_left small]
    rcases h with ⟨full, stuck⟩ | ⟨rfl, pushed⟩
    · rw [ite_eq_left full, invalide_spec stuck]
      rfl
    · rw [ite_eq_right (by omega : ¬ (-1 : Int) ≠ -1), pile_spec pushed,
        ite_eq_right (by omega : ¬ op = 2)]
  rw [ite_eq_right (by omega : ¬ op < 2)]
  rcases h with ⟨empty, stuck⟩ | ⟨full, h⟩
  · rw [ite_eq_left empty, invalide_spec stuck]
    rfl
  rw [ite_eq_right full]
  rcases h with ⟨two, negated⟩ | ⟨other, h⟩
  · rw [ite_eq_left two, pile_spec negated, ite_eq_left two]
  rw [ite_eq_right other]
  rcases h with ⟨high, stuck⟩ | ⟨jump, args, ⟨_, ⟨target, aimed, _, ⟨_, ⟨_, ⟨taken, jumped, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    branched⟩
  · rw [ite_eq_left high, invalide_spec stuck]
    rfl
  rw [ite_eq_right (by omega : ¬ 16388 < op)]
  cases cible_spec aimed
  cases saute_spec jumped
  rw [branche_spec branched]
  by_cases out : (if op < 8196 then pc + (op - 3) else pc + (op - 8196)) ≤ pc ∨
      (code.size : Int) < (if op < 8196 then pc + (op - 3) else pc + (op - 8196))
  · rw [ite_eq_left out, ite_eq_left out]
    rfl
  rw [ite_eq_right out, ite_eq_right out]
  by_cases take : (op < 8196 ∧ val = 0) ∨ (8196 ≤ op ∧ val = 1)
  · rw [ite_eq_left (decide_eq_true take), ite_eq_left take]
  · rw [ite_eq_right (by simpa using take), ite_eq_right take]

/-- `count` steps of the circuit. -/
def steps (code : Array Int) : Nat → State → State
  | 0, s => s
  | k + 1, s => step code (steps code k s)

/-- A successful `avancer` is some number of steps of `step`, and ends at a valid position. -/
theorem avancer_spec {code : Array Int} {pc val size : Int} {w : Value}
    (h : Fn prt "NoyauCircuit::avancer" [.vector code, .num pc, .num val, .num size] (.success w)) :
    ∃ count, w = etat (steps code count (pc, val, -1)).1 (steps code count (pc, val, -1)).2.1
      (steps code count (pc, val, -1)).2.2 ∧ 0 ≤ (steps code count (pc, val, -1)).1 := by
  open_fn h "NoyauCircuit::avancer"
  obtain ⟨_, _, _, _, _, ⟨n, _, _, loop⟩, position, ⟨owner, fields, shape, found⟩, p, rfl,
    valid⟩ := h
  have reached : w = etat (steps code n.toNat (pc, val, -1)).1
      (steps code n.toNat (pc, val, -1)).2.1 (steps code n.toNat (pc, val, -1)).2.2 := by
    refine Iter.invariant (P := fun k x => x = etat (steps code k (pc, val, -1)).1
      (steps code k (pc, val, -1)).2.1 (steps code k (pc, val, -1)).2.2) loop rfl ?_
    rintro k a b _ rfl turn
    exact pas_spec turn
  refine ⟨n.toNat, reached, ?_⟩
  rw [reached] at shape
  cases shape
  simp [List.lookup] at found
  omega

end Pendula.Proof.Pilot.Witness
