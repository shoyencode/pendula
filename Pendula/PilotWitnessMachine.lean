import Pendula.PilotWitnessCircuit

/-!
The circuit as a machine that answers its own requests for atoms. It is
deterministic, so what one execution reaches at the end of the code is what
every execution reaches there.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-- The register value of a boolean. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- One instruction: `ans` gives the atoms. No step at the end or on a refusal. -/
def next (code : Array Int) (ans : Nat → Bool) : Int × Int → Option (Int × Int)
  | (pc, val) =>
    if pc < 0 ∨ pc = code.size then none
    else match code[pc.toNat]? with
      | none => none
      | some op =>
        if op < 0 then
          if val ≠ -1 ∨ op < -8192 then none else some (pc + 1, bit (ans (-1 - op).toNat))
        else
          let s := step code (pc, val, -1)
          if s.1 < 0 then none else some (s.1, s.2.1)

theorem next_at {code : Array Int} {ans : Nat → Bool} {pc val op : Int} (low : 0 ≤ pc)
    (full : pc ≠ code.size) (found : code[pc.toNat]? = some op) :
    next code ans (pc, val) =
      if op < 0 then
        if val ≠ -1 ∨ op < -8192 then none else some (pc + 1, bit (ans (-1 - op).toNat))
      else if (step code (pc, val, -1)).1 < 0 then none
      else some ((step code (pc, val, -1)).1, (step code (pc, val, -1)).2.1) := by
  have inside : ¬ (pc < 0 ∨ pc = code.size) := by omega
  simp only [next, ite_eq_right inside, found]

inductive Reach (code : Array Int) (ans : Nat → Bool) (first : Int × Int) : Int × Int → Prop
  | start : Reach code ans first first
  | move {a b : Int × Int} : Reach code ans first a → next code ans a = some b → Reach code ans first b

variable {code : Array Int} {ans : Nat → Bool}

theorem Reach.trans {a b c : Int × Int} (ab : Reach code ans a b) (bc : Reach code ans b c) :
    Reach code ans a c := by
  induction bc with
  | start => exact ab
  | move _ one ih => exact .move ih one

/-- From one start, two states where the machine stops are the same. -/
theorem Reach.unique {a b c : Int × Int} (ab : Reach code ans a b) (ac : Reach code ans a c)
    (stopB : next code ans b = none) (stopC : next code ans c = none) : b = c := by
  have front : ∀ {x y : Int × Int}, Reach code ans x y → x = y ∨
      ∃ z, next code ans x = some z ∧ Reach code ans z y := by
    intro x y h
    induction h with
    | start => exact .inl rfl
    | move _ one ih =>
      rcases ih with rfl | ⟨z, first, rest⟩
      · exact .inr ⟨_, one, .start⟩
      · exact .inr ⟨z, first, .move rest one⟩
  have later : ∀ {x y : Int × Int}, Reach code ans x y → next code ans y = none →
      ∀ z, Reach code ans x z → Reach code ans z y := by
    intro x y xy stop z xz
    induction xz with
    | start => exact xy
    | @move p q _ one ih =>
      rcases front ih with rfl | ⟨r, first, rest⟩
      · rw [stop] at one; cases one
      · rw [one] at first; cases first; exact rest
  rcases front (later ab stopB c ac) with same | ⟨z, one, _⟩
  · exact same.symm
  · rw [stopC] at one; cases one

/-- A state of `step` seen from the start: invalid, after a whole instruction, or
waiting for the atom that the instruction before asked for. -/
def Follows (code : Array Int) (ans : Nat → Bool) (first : Int × Int) : State → Prop
  | (pc, val, atom) =>
    pc < 0 ∨ (atom = -1 ∧ Reach code ans first (pc, val)) ∨
      (0 ≤ atom ∧ atom < 8192 ∧ val = -1 ∧ ∃ q, pc = q + 1 ∧ 0 ≤ q ∧ q ≠ code.size ∧
        Reach code ans first (q, -1) ∧ code[q.toNat]? = some (-1 - atom))

theorem follows_step {first : Int × Int} {s : State} (h : Follows code ans first s) :
    Follows code ans first (step code s) := by
  obtain ⟨pc, val, atom⟩ := s
  by_cases stopped : pc < 0 ∨ pc = code.size ∨ 0 ≤ atom
  · have same : step code (pc, val, atom) = (pc, val, atom) := by
      unfold step
      exact ite_eq_left stopped
    rwa [same]
  have low : 0 ≤ pc := by
    rcases Int.lt_or_le pc 0 with less | ok
    · exact absurd (.inl less) stopped
    · exact ok
  have full : pc ≠ code.size := fun eq => stopped (.inr (.inl eq))
  obtain ⟨rfl, reached⟩ : atom = -1 ∧ Reach code ans first (pc, val) := by
    rcases h with less | now | ⟨asked, _⟩
    · omega
    · exact now
    · exact absurd (.inr (.inr asked)) stopped
  cases found : code[pc.toNat]? with
  | none =>
    have same : step code (pc, val, -1) = (pc, val, -1) := by
      unfold step
      dsimp only
      rw [ite_eq_right stopped, found]
    rw [same]
    exact .inr (.inl ⟨rfl, reached⟩)
  | some op =>
    by_cases negative : op < 0
    · have eq : step code (pc, val, -1) =
          if val ≠ -1 ∨ op < -8192 then bad else (pc + 1, -1, -1 - op) := by
        unfold step
        dsimp only
        rw [ite_eq_right stopped, found]
        dsimp only
        rw [ite_eq_left negative]
      rw [eq]
      by_cases invalid : val ≠ -1 ∨ op < -8192
      · rw [ite_eq_left invalid]
        exact .inl (show (-1 : Int) < 0 by omega)
      rw [ite_eq_right invalid]
      have empty : val = -1 := by omega
      subst empty
      refine .inr (.inr ⟨by omega, by omega, rfl, pc, rfl, low, full, reached, ?_⟩)
      rw [found]
      congr 1
      omega
    · have shape : step code (pc, val, -1) = bad ∨ (step code (pc, val, -1)).2.2 = -1 := by
        unfold step
        dsimp only
        rw [ite_eq_right stopped, found]
        dsimp only
        rw [ite_eq_right negative]
        repeat' split
        all_goals first | exact .inl rfl | exact .inr rfl
      rcases shape with invalid | done
      · rw [invalid]
        exact .inl (show (-1 : Int) < 0 by omega)
      have one : ¬ (step code (pc, val, -1)).1 < 0 → next code ans (pc, val) =
          some ((step code (pc, val, -1)).1, (step code (pc, val, -1)).2.1) := fun valid => by
        rw [next_at low full found, ite_eq_right negative, ite_eq_right valid]
      generalize step code (pc, val, -1) = after at one done ⊢
      obtain ⟨to, register, asked⟩ := after
      by_cases wrong : to < 0
      · exact .inl wrong
      exact .inr (.inl ⟨done, .move reached (one wrong)⟩)

theorem follows_steps {first : Int × Int} {s : State} (h : Follows code ans first s) (count : Nat) :
    Follows code ans first (steps code count s) := by
  induction count with
  | zero => exact h
  | succ k ih => exact follows_step ih

end Pendula.Proof.Pilot.Witness
