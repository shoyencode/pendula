import Pendula.PilotWitnessBase

/-!
The values that digit and bit vectors stand for: little-endian, in base `2^30`
and in base two.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

/-- The number written by the digits `xs` in base `2^30`. -/
def value : List Int → Int
  | [] => 0
  | d :: ds => d + 1073741824 * value ds

/-- The number written by the bits `xs`. -/
def bits : List Int → Int
  | [] => 0
  | b :: bs => b + 2 * bits bs

theorem value_append (xs ys : List Int) :
    value (xs ++ ys) = value xs + 1073741824 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Int.pow_succ', Int.mul_add,
      Int.mul_assoc]
    omega

theorem bits_append (xs ys : List Int) :
    bits (xs ++ ys) = bits xs + 2 ^ xs.length * bits ys := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [List.cons_append, bits, ih, List.length_cons, Int.pow_succ', Int.mul_add,
      Int.mul_assoc]
    omega

theorem take_succ_getD (xs : List Int) (i : Nat) (inside : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs.getD i 0] := by
  rw [List.take_add_one]
  simp [List.getD_eq_getElem?_getD, inside]

/-- One more digit of `xs`, or a zero past its end. -/
theorem value_take_succ (xs : List Int) (i : Nat) :
    value (xs.take (i + 1)) = value (xs.take i) + 1073741824 ^ i * xs.getD i 0 := by
  by_cases inside : i < xs.length
  · rw [take_succ_getD xs i inside, value_append]
    simp [value, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  · have past : xs.length ≤ i := Nat.le_of_not_lt inside
    rw [List.take_of_length_le (Nat.le_succ_of_le past), List.take_of_length_le past,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none past]
    simp

theorem bits_take_succ (xs : List Int) (i : Nat) :
    bits (xs.take (i + 1)) = bits (xs.take i) + 2 ^ i * xs.getD i 0 := by
  by_cases inside : i < xs.length
  · rw [take_succ_getD xs i inside, bits_append]
    simp [bits, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  · have past : xs.length ≤ i := Nat.le_of_not_lt inside
    rw [List.take_of_length_le (Nat.le_succ_of_le past), List.take_of_length_le past,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none past]
    simp

/-- A loop that pushes `from[start + j]` for `j < k` has copied a block. -/
theorem copied_block {turn : Nat → Pendula.Front.Value → Pendula.Front.Value → Prop} {source : Array Int} {start : Int}
    {count : Nat} {out : Pendula.Front.Value} (nonneg : 0 ≤ start)
    (loop : Pendula.Front.Iter turn count (.vector #[]) out)
    (step : ∀ i (acc : Array Int) b, turn i (.vector acc) b →
      ∃ x, source[(start + i).toNat]? = some x ∧ b = .vector (acc.push x)) :
    ∃ items : Array Int, out = .vector items ∧ items.toList =
      (source.toList.drop start.toNat).take count ∧ items.size = count := by
  refine Pendula.Front.Iter.invariant (P := fun k x => ∃ items : Array Int, x = .vector items ∧
    items.toList = (source.toList.drop start.toNat).take k ∧ items.size = k) loop
    ⟨#[], rfl, by simp, rfl⟩ ?_
  rintro i a b _ ⟨acc, rfl, content, size⟩ one
  obtain ⟨x, found, rfl⟩ := step i acc b one
  refine ⟨_, rfl, ?_, by simp [size]⟩
  have at_ : (source.toList.drop start.toNat)[i]? = some x := by
    rw [List.getElem?_drop, Array.getElem?_toList, ← found]
    congr 1
    omega
  rw [Array.toList_push, content, List.take_add_one, at_]
  rfl

end Pendula.Proof.Pilot.Witness
