import Pendula.Core

set_option autoImplicit false

namespace Pendula.Transitions

-- Use the constructors of Int order to keep the proof axiom-free.
private theorem nonnegativeOfNat {x : Int} (h : 0 ≤ x) : ∃ n : Nat, x = Int.ofNat n := by
  cases x with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc _ => cases h

private theorem ofNatLE {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := by
  cases a with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Int.natCast_nonneg _⟩
  | succ a =>
    change Int.NonNeg (Int.subNatNat b a.succ) ↔ a.succ ≤ b
    unfold Int.subNatNat
    cases hDiff : a.succ - b with
    | zero => exact ⟨fun _ => Nat.le_of_sub_eq_zero hDiff, fun _ => .mk _⟩
    | succ _ =>
      constructor
      · intro h
        cases h
      · intro hLE
        have hZero : a.succ - b = 0 := Nat.eq_zero_of_le_zero (by
          rw [← Nat.sub_self b]
          exact Nat.sub_le_sub_right hLE b)
        exact Nat.noConfusion (hDiff.symm.trans hZero)

/-- Local arithmetic for `Transitions::annuler::ann_succes`, with the target
present. The bounds are consequences of state validity, not preconditions of
the public operation. `fitsI32` is the evaluator's checked I32 range test;
`ann_succes` observes the same exact sum with `as_int`.

The inputs come from the same before-state and call. Changing the observer
changes only its identifier and the corresponding reading. The projection
does not determine the global sum or establish a general frame property. -/
theorem ann_succes_no_overflow (disponible quantite total : Int)
    (hDisponible : 0 ≤ disponible) (hQuantite : 0 ≤ quantite)
    (hSomme : disponible + quantite ≤ total) (hTotal : total ≤ 2147483647) :
    0 ≤ disponible + quantite ∧ disponible + quantite ≤ total ∧
      Front.fitsI32 (disponible + quantite) = true := by
  obtain ⟨d, rfl⟩ := nonnegativeOfNat hDisponible
  obtain ⟨q, rfl⟩ := nonnegativeOfNat hQuantite
  change Int.ofNat (d + q) ≤ total at hSomme
  refine ⟨Int.natCast_nonneg _, hSomme, ?_⟩
  have hMin : (-2147483648 : Int) ≤ Int.ofNat (d + q) := Int.NonNeg.mk _
  have hMax : Int.ofNat (d + q) ≤ 2147483647 := by
    cases total with
    | ofNat _ => exact ofNatLE.mpr (Nat.le_trans (ofNatLE.mp hSomme) (ofNatLE.mp hTotal))
    | negSucc _ =>
      generalize d + q = sum at hSomme
      cases sum <;> cases hSomme
  change (decide ((-2147483648 : Int) ≤ Int.ofNat (d + q)) &&
    decide (Int.ofNat (d + q) ≤ (2147483647 : Int))) = true
  rw [decide_eq_true hMin, decide_eq_true hMax]
  rfl

#print axioms ann_succes_no_overflow

end Pendula.Transitions
