/-!
The value of a list of digits in base 2^30, least significant first, as the
modules of the pilot hold a natural number.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Closure

/-- The base of the digits, `KernelNat::Base`. -/
def base : Int := 1073741824

def val : List Int → Int
  | [] => 0
  | d :: ds => d + base * val ds

theorem val_append (xs ys : List Int) : val (xs ++ ys) = val xs + base ^ xs.length * val ys := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih =>
    simp only [List.cons_append, val, ih, List.length_cons, Int.pow_succ, Int.mul_add]
    ac_rfl

theorem val_push (xs : List Int) (c : Int) : val (xs ++ [c]) = val xs + base ^ xs.length * c := by
  simp [val_append, val]

theorem val_take_succ (xs : List Int) (i : Nat) :
    val (xs.take (i + 1)) = val (xs.take i) + base ^ i * xs[i]?.getD 0 := by
  by_cases h : i < xs.length
  · rw [List.take_succ_eq_append_getElem h, val_push, List.length_take_of_le (Nat.le_of_lt h),
      List.getElem?_eq_getElem h]
    rfl
  · have le : xs.length ≤ i := Nat.le_of_not_lt h
    rw [List.take_of_length_le le, List.take_of_length_le (Nat.le_succ_of_le le),
      List.getElem?_eq_none le]
    simp

/-- Digits in range give a value in range. -/
theorem val_bounds (xs : List Int) (digits : ∀ d ∈ xs, 0 ≤ d ∧ d < base) :
    0 ≤ val xs ∧ val xs < base ^ xs.length := by
  induction xs with
  | nil => exact ⟨by simp [val], by simp [val]⟩
  | cons x xs ih =>
    have head := digits x List.mem_cons_self
    have tail := ih (fun d member => digits d (List.mem_cons_of_mem _ member))
    have positive : (0 : Int) ≤ base := by decide
    refine ⟨?_, ?_⟩
    · have := Int.mul_nonneg positive tail.1
      simp only [val]
      omega
    · have le : val xs + 1 ≤ base ^ xs.length := by omega
      have := Int.mul_le_mul_of_nonneg_left le positive
      rw [Int.mul_add, Int.mul_one] at this
      simp only [val, List.length_cons, Int.pow_succ]
      rw [Int.mul_comm (base ^ xs.length)]
      omega

end Pendula.Proof.Pilot.Closure
