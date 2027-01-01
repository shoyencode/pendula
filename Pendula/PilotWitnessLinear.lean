import Pendula.PilotWitnessArith

/-!
The linear evaluation of the pilot, `KernelWitness::scalar`: the bias plus, block
by block, each coefficient times its input value.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

theorem blockEnd_spec {d l n : Int} {v : Value}
    (h : Fn prt "KernelBlocks::blockEnd" [.num d, .num l, .num n] (.success v)) :
    v = .num (d + l) ∧ 0 ≤ d ∧ 1 ≤ l := by
  open_fn h "KernelBlocks::blockEnd"
  obtain ⟨⟨x, ⟨y, first, second⟩, rfl, width⟩, _, rfl⟩ := h
  have middle : y = .truth false ∧ 0 ≤ d := by
    rcases second with ⟨rfl, ⟨n, _⟩ | ⟨_, bad⟩⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩
    · exact ⟨rfl, n⟩
    all_goals cases bad
  exact ⟨rfl, middle.2, width⟩

def resultState (total : Array Int) (valid : Bool) : Value :=
  .record "KernelWitness::State" [("total", .vector total), ("valid", .truth valid)]

def cursor (total : Array Int) (valid : Bool) (coeffStart valueStart : Int) : Value :=
  .record "KernelWitness::Cursor" [("state", resultState total valid),
    ("coeffStart", .num coeffStart), ("valueStart", .num valueStart)]

theorem advance_spec {c b t : Array Int} {ok : Bool} {v : Value}
    (h : Fn prt "KernelWitness::advance" [.vector c, .vector b, resultState t ok] v) :
    ∃ t' ok', v = resultState t' ok' ∧ (ok' = true → ok = true ∧
      value t'.toList = value t.toList + value c.toList * bits b.toList) := by
  unfold resultState at h
  open_fn h "KernelWitness::advance"
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, multiplied, ⟨_, added, rfl⟩ | ⟨_, _, _, rfl⟩⟩ |
    ⟨_, _, _, rfl⟩⟩
  · exact ⟨t, false, rfl, fun bad => by cases bad⟩
  · obtain ⟨p, rfl, product⟩ := product_spec multiplied
    obtain ⟨r, rfl, sum⟩ := sumDigits_spec added
    exact ⟨r, true, rfl, fun _ => ⟨rfl, by rw [sum, product]⟩⟩
  · exact ⟨t, false, rfl, fun bad => by cases bad⟩
  · exact ⟨t, false, rfl, fun bad => by cases bad⟩

theorem stop_spec {t : Array Int} {ok : Bool} {s u : Int} {v : Value}
    (h : Fn prt "KernelWitness::stop" [cursor t ok s u] v) : v = cursor t false s u := by
  unfold cursor resultState at h
  open_fn h "KernelWitness::stop"
  exact h

/-- A block of `count` items from `start`. -/
def block (items : List Int) (start count : Nat) : List Int := (items.drop start).take count

/-- The bits up to the last one that is not zero stand for the same number. -/
private theorem bits_trimmed (xs : List Int) (last : Nat)
    (zeros : ∀ j, last ≤ j → xs.getD j 0 = 0) : bits (xs.take last) = bits xs := by
  have longer : ∀ k, bits (xs.take (last + k)) = bits (xs.take last) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, bits_take_succ, zeros _ (Nat.le_add_right _ _), ih]
      simp
  have whole := longer xs.length
  rw [List.take_of_length_le (Nat.le_add_left _ _)] at whole
  exact whole.symm

theorem advanceBlock_spec {c b t : Array Int} {w s u : Int} {ok : Bool} {v : Value}
    (h : Fn prt "KernelWitness::advanceBlock" [.vector c, .vector b, .num w, cursor t ok s u] v) :
    ∃ t' ok' s' u', v = cursor t' ok' s' u' ∧ (ok' = true → ok = true ∧ s' = s + w ∧ u' = u + 32 ∧
      (0 ≤ s → 0 ≤ u → value t'.toList = value t.toList +
        value (block c.toList s.toNat w.toNat) * bits (block b.toList u.toNat 32))) := by
  unfold cursor resultState at h
  open_fn h "KernelWitness::advanceBlock"
  have stops : ∀ {v : Value}, Fn prt "KernelWitness::stop" [cursor t ok s u] v →
      ∃ t' ok' s' u', v = cursor t' ok' s' u' ∧ (ok' = true → ok = true ∧ s' = s + w ∧
        u' = u + 32 ∧ (0 ≤ s → 0 ≤ u → value t'.toList = value t.toList +
          value (block c.toList s.toNat w.toNat) * bits (block b.toList u.toNat 32))) := by
    intro v stopped
    exact ⟨t, false, s, u, stop_spec stopped, fun bad => by cases bad⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, first, ⟨_, second, coeff, ⟨n, _, rfl, copyCoeff⟩,
    raw, ⟨m, _, rfl, copyRaw⟩, lastValue, ⟨m', _, rfl, findLast⟩, used, ⟨last, lastNonneg,
    isLast, copyUsed⟩, _, ⟨_, advanced, rfl⟩, _, ordered, rfl⟩ | ⟨_, _, _, stopped⟩⟩ |
    ⟨_, _, _, stopped⟩⟩
  · exact ⟨t, false, s, u, rfl, fun bad => by cases bad⟩
  · obtain ⟨rfl, lowS, _⟩ := blockEnd_spec first
    obtain ⟨rfl, lowU, _⟩ := blockEnd_spec second
    obtain ⟨coeffItems, rfl, coeffIs, _⟩ := copied_block lowS copyCoeff
      (fun i acc after one => by
        obtain ⟨_, same, _, x, found, rfl⟩ := one
        cases same
        exact ⟨x, found, rfl⟩)
    obtain ⟨rawItems, rfl, rawIs, rawSize⟩ := copied_block lowU copyRaw
      (fun i acc after one => by
        obtain ⟨_, same, _, x, found, rfl⟩ := one
        cases same
        exact ⟨x, found, rfl⟩)
    have found : ∃ k : Nat, lastValue = .num k ∧ k ≤ (32 : Int).toNat ∧
        ∀ j, k ≤ j → j < (32 : Int).toNat → rawItems.toList.getD j 0 = 0 := by
      refine Iter.invariant (P := fun i x => ∃ k : Nat, x = .num k ∧ k ≤ i ∧
        ∀ j, k ≤ j → j < i → rawItems.toList.getD j 0 = 0) findLast
        ⟨0, rfl, Nat.le_refl _, fun j _ bad => absurd bad (Nat.not_lt_zero j)⟩ ?_
      rintro i old new _ ⟨k, rfl, below, zeros⟩ (⟨_, rfl⟩ | ⟨⟨x, ⟨_, same, y, read, rfl⟩, zero⟩, rfl⟩)
      · exact ⟨i + 1, by simp, Nat.le_refl _, fun j low high => by omega⟩
      · cases same
        refine ⟨k, rfl, Nat.le_succ_of_le below, fun j low high => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp high with earlier | rfl
        · exact zeros j low earlier
        · rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, read, zero y rfl]
          rfl
    obtain ⟨k, atK, _, zeros⟩ := found
    rw [isLast] at atK
    cases atK
    obtain ⟨usedItems, rfl, usedIs, _⟩ := copied_block (Int.le_refl 0) copyUsed
      (fun i acc after one => by
        obtain ⟨_, same, x, ⟨_, items, read⟩, rfl⟩ := one
        cases same
        cases items
        exact ⟨x, by simpa using read, rfl⟩)
    have usedBits : bits usedItems.toList = bits rawItems.toList := by
      rw [usedIs]
      simp only [Int.toNat_zero, List.drop_zero, Int.toNat_natCast]
      refine bits_trimmed _ _ fun j low => ?_
      by_cases inside : j < (32 : Int).toNat
      · exact zeros j low inside
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rawSize]; omega)]
        rfl
    obtain ⟨t', ok', rfl, grows⟩ := advance_spec advanced
    simp [List.lookup] at ordered
    subst ordered
    refine ⟨t', ok', _, _, rfl, fun good => ?_⟩
    obtain ⟨_, total⟩ := grows good
    refine ⟨rfl, rfl, rfl, fun _ _ => ?_⟩
    rw [total, usedBits, coeffIs, rawIs]
    rfl
  · exact stops stopped
  · exact stops stopped

/-- The sum, over the first `count` blocks, of coefficient times value. -/
def blocksSum (coefficients values : List Int) (width : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => blocksSum coefficients values width k +
      value (block coefficients (k * width) width) * bits (block values (k * 32) 32)

theorem scalar_spec {c b d : Array Int} {w n : Int} {v : Value}
    (h : Fn prt "KernelWitness::scalar" [.vector d, .vector c, .vector b, .num w, .num n]
      (.success v)) :
    ∃ r : Array Int, v = .vector r ∧
      value r.toList = value d.toList + blocksSum c.toList b.toList w.toNat n.toNat := by
  open_fn h "KernelWitness::scalar"
  obtain ⟨⟨_, ⟨_, _, atLeast⟩, rfl, _⟩, _, _, _, _, _, _, _, final, ⟨_, _, rfl, loop⟩,
    ⟨_, _, ⟨_, _, rfl, stateLook⟩, isValid⟩, _, fields, ⟨_, _, shape, stateLook'⟩, totalLook⟩ := h
  have nonnegative : 0 ≤ w := by
    rcases atLeast with ⟨_, ⟨positive, _⟩ | ⟨_, bad⟩⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩
    · omega
    all_goals cases bad
  have kept := Iter.invariant (P := fun i st => ∃ t ok s u, st = cursor t ok s u ∧ (ok = true →
      s = i * w ∧ u = i * 32 ∧ value t.toList =
        value d.toList + blocksSum c.toList b.toList w.toNat i)) loop
      ⟨d, true, 0, 0, rfl, fun _ => by simp [blocksSum]⟩ (fun i st after _ holds turn => by
    obtain ⟨t, ok, s, u, rfl, holds⟩ := holds
    obtain ⟨t', ok', s', u', rfl, grows⟩ := advanceBlock_spec turn
    refine ⟨t', ok', s', u', rfl, fun good => ?_⟩
    obtain ⟨before, rfl, rfl, total⟩ := grows good
    obtain ⟨sAt, uAt, sofar⟩ := holds before
    have position : 0 ≤ s := by
      rw [sAt]
      exact Int.mul_nonneg (by omega) nonnegative
    have first : s.toNat = i * w.toNat := by
      rw [sAt, Int.toNat_mul (by omega) nonnegative]
      rfl
    have second : u.toNat = i * 32 := by omega
    refine ⟨?_, by omega, ?_⟩
    · rw [sAt, Int.natCast_add, Int.add_mul]
      simp
    · rw [total position (by omega), sofar, first, second, blocksSum, Int.add_assoc])
  obtain ⟨t, ok, s, u, same, holds⟩ := kept
  unfold cursor resultState at same
  cases same
  cases shape
  simp [List.lookup] at stateLook stateLook'
  obtain ⟨_, rfl⟩ := stateLook
  obtain ⟨_, rfl⟩ := stateLook'
  simp [List.lookup] at isValid totalLook
  subst totalLook
  obtain ⟨_, _, total⟩ := holds isValid
  exact ⟨t, rfl, total⟩

end Pendula.Proof.Pilot.Witness
