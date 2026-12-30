import Pendula.PilotWitnessDigits

/-!
What the arithmetic of the pilot computes when it succeeds: the sum of two digit
vectors (`sumDigits`), their order (`infOuEgal`) and the product of a digit
vector by a bit vector (`produit`), all of `NoyauSomme`.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-- A loop of the pilot reads `items[i]`, or zero past the end. -/
theorem read_or_zero {items : Array Int} {i : Nat} {v : Value}
    (h : (i < items.size ∧ ∃ x, items[i]? = some x ∧ v = .num x) ∨ items.size ≤ i ∧ v = .num 0) :
    v = .num (items.toList.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rcases h with ⟨_, x, found, rfl⟩ | ⟨past, rfl⟩
  · rw [found]
    rfl
  · rw [Array.getElem?_eq_none past]
    rfl

/-! ### One digit -/

theorem addDigit_spec {a b c : Int} {v : Value}
    (h : Fn prt "NoyauNat::addDigit" [.num a, .num b, .num c] (.success v)) :
    ∃ low high : Int, v = .record "NoyauNat::Nat60" [("low", .num low), ("high", .num high)] ∧
      low + 1073741824 * high = a + b + c ∧ (high = 0 ∨ high = 1) := by
  open_fn h "NoyauNat::addDigit"
  rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact ⟨_, _, rfl, by omega, .inr rfl⟩
  · exact ⟨_, _, rfl, by omega, .inl rfl⟩

theorem ordreSuivant_spec {a b p : Int} {v : Value}
    (h : Fn prt "NoyauNat::ordreSuivant" [.num a, .num b, .num p] (.success v)) :
    (0 ≤ a ∧ a < 1073741824) ∧ (0 ≤ b ∧ b < 1073741824) ∧
      v = .num (if a < b then -1 else if b < a then 1 else p) := by
  open_fn h "NoyauNat::ordreSuivant"
  obtain ⟨⟨x, ⟨y, first, second⟩, rfl, high⟩, result⟩ := h
  have middle : y = .truth false ∧ 0 ≤ b := by
    rcases second with ⟨rfl, ⟨n, _⟩ | ⟨_, bad⟩⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩
    · exact ⟨rfl, n⟩
    all_goals cases bad
  obtain ⟨rfl, low⟩ := middle
  have range : 0 ≤ a ∧ a < 1073741824 := by
    rcases first with ⟨n, ⟨m, _⟩ | ⟨_, bad⟩⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩
    · exact ⟨n, m⟩
    all_goals cases bad
  refine ⟨range, ⟨low, high⟩, ?_⟩
  rcases result with ⟨less, rfl⟩ | ⟨_, ⟨more, rfl⟩ | ⟨equal, rfl⟩⟩
  · rw [ite_eq_left less]
  · rw [ite_eq_right (by omega : ¬ a < b), ite_eq_left more]
  · rw [ite_eq_right (by omega : ¬ a < b), ite_eq_right (by omega : ¬ b < a)]

/-! ### Sum -/

def sumState (digits : Array Int) (carry : Int) (valid : Bool) : Value :=
  .record "NoyauSomme::Etat"
    [("digits", .vector digits), ("carry", .num carry), ("valid", .truth valid)]

theorem sum_step {x y c : Int} {d : Array Int} {ok : Bool} {v : Value}
    (h : Fn prt "NoyauSomme::avance" [.num x, .num y, sumState d c ok] v) :
    ∃ d' c' ok', v = sumState d' c' ok' ∧ (ok' = true → ok = true ∧
      ∃ low, d' = d.push low ∧ low + 1073741824 * c' = x + y + c ∧ (c' = 0 ∨ c' = 1)) := by
  unfold sumState at h
  open_fn h "NoyauSomme::avance"
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨w, added, z, ⟨_, ⟨low, ⟨_, lows, shapeLow, lookLow⟩, rfl⟩,
    _, ⟨high, ⟨_, highs, shapeHigh, lookHigh⟩, rfl⟩, rfl⟩, _, ordered, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact ⟨d, c, false, rfl, fun bad => by cases bad⟩
  · obtain ⟨l, hi, rfl, exact_, carry⟩ := addDigit_spec added
    cases shapeLow
    cases shapeHigh
    simp [List.lookup] at lookLow lookHigh
    subst lookLow lookHigh
    simp [List.lookup] at ordered
    subst ordered
    exact ⟨_, _, true, rfl, fun _ => ⟨rfl, l, rfl, exact_, carry⟩⟩
  · exact ⟨d, c, false, rfl, fun bad => by cases bad⟩

theorem sumDigits_spec {a b : Array Int} {v : Value}
    (h : Fn prt "NoyauSomme::sumDigits" [.vector a, .vector b] (.success v)) :
    ∃ r : Array Int, v = .vector r ∧ value r.toList = value a.toList + value b.toList := by
  open_fn h "NoyauSomme::sumDigits"
  obtain ⟨count, longest, final, ⟨n, _, rfl, loop⟩, ⟨_, fields, shape, isValid⟩, result⟩ := h
  have most : a.size ≤ n.toNat ∧ b.size ≤ n.toNat := by
    rcases longest with ⟨_, same⟩ | ⟨_, same⟩ <;> injection same with same <;> omega
  have kept : ∃ d c ok, final = sumState d c ok ∧ (ok = true → d.size = n.toNat ∧
      value d.toList + 1073741824 ^ n.toNat * c =
        value (a.toList.take n.toNat) + value (b.toList.take n.toNat) ∧ (c = 0 ∨ c = 1)) := by
    refine Iter.invariant (P := fun i st => ∃ d c ok, st = sumState d c ok ∧ (ok = true →
      d.size = i ∧ value d.toList + 1073741824 ^ i * c =
        value (a.toList.take i) + value (b.toList.take i) ∧ (c = 0 ∨ c = 1))) loop
      ⟨#[], 0, true, rfl, fun _ => ⟨rfl, by simp [value], .inl rfl⟩⟩ ?_
    rintro i st after _ ⟨d, c, ok, rfl, holds⟩ ⟨_, ⟨x, first, _, ⟨y, second, rfl⟩, rfl⟩, turn⟩
    cases read_or_zero first
    cases read_or_zero second
    obtain ⟨d', c', ok', rfl, grows⟩ := sum_step turn
    refine ⟨d', c', ok', rfl, fun good => ?_⟩
    obtain ⟨before, low, rfl, digit, carry⟩ := grows good
    obtain ⟨size, total, _⟩ := holds before
    refine ⟨by simp [size], ?_, carry⟩
    rw [value_take_succ, value_take_succ, Array.toList_push, value_append, Array.length_toList,
      size]
    have scaled := congrArg (fun z => 1073741824 ^ i * z) digit
    simp only [Int.mul_add] at scaled
    simp only [value, Int.mul_zero, Int.add_zero, Int.pow_succ, Int.mul_assoc]
    omega
  obtain ⟨d, c, ok, rfl, holds⟩ := kept
  unfold sumState at shape
  cases shape
  simp [List.lookup] at isValid
  obtain ⟨size, total, _⟩ := holds isValid
  rw [List.take_of_length_le (by simpa using most.1),
    List.take_of_length_le (by simpa using most.2)] at total
  rcases result with ⟨⟨carry, ⟨_, _, shape, look⟩, zero⟩, _, _, shape', digits⟩ |
    ⟨⟨carry, ⟨_, _, shape, look⟩, _⟩, items, ⟨_, _, shape', digits⟩, last, ⟨_, _, shape'', look''⟩,
      rfl⟩
  · unfold sumState at shape shape'
    cases shape
    cases shape'
    simp [List.lookup] at look digits
    subst look digits
    have none_ : c = 0 := zero c rfl
    subst none_
    exact ⟨d, rfl, by simpa using total⟩
  · unfold sumState at shape' shape''
    cases shape'
    cases shape''
    simp [List.lookup] at digits look''
    subst digits look''
    refine ⟨_, rfl, ?_⟩
    rw [Array.toList_push, value_append, Array.length_toList, size]
    simpa [value] using total

/-! ### Order -/

/-- The sign of the comparison of two numbers. -/
def order (x y : Int) : Int := if x < y then -1 else if y < x then 1 else 0

def orderState (sign : Int) (valid : Bool) : Value :=
  .record "NoyauSomme::Ordre" [("signe", .num sign), ("valid", .truth valid)]

/-- One more digit above numbers below the base power decides the order, unless equal. -/
private theorem order_step {p u w x y : Int} (positive : 0 < p) (lowU : 0 ≤ u) (highU : u < p)
    (lowW : 0 ≤ w) (highW : w < p) :
    order (u + p * x) (w + p * y) = if x < y then -1 else if y < x then 1 else order u w := by
  have above : ∀ s t : Int, s < t → p * s + p ≤ p * t := fun s t less => by
    have := Int.mul_le_mul_of_nonneg_left (show s + 1 ≤ t by omega) (Int.le_of_lt positive)
    rwa [Int.mul_add, Int.mul_one] at this
  unfold order
  by_cases less : x < y
  · have := above x y less
    rw [ite_eq_left less, ite_eq_left (by omega : u + p * x < w + p * y)]
  by_cases more : y < x
  · have := above y x more
    rw [ite_eq_right less, ite_eq_left more, ite_eq_right (by omega : ¬ u + p * x < w + p * y),
      ite_eq_left (by omega : w + p * y < u + p * x)]
  have same : x = y := by omega
  subst same
  simp only [Int.add_lt_add_iff_right, ite_eq_right less]

private theorem bounded_step {p u x : Int} (positive : 0 < p) (lowU : 0 ≤ u) (highU : u < p)
    (low : 0 ≤ x) (high : x < 1073741824) : 0 ≤ u + p * x ∧ u + p * x < p * 1073741824 := by
  have := Int.mul_nonneg (Int.le_of_lt positive) low
  have := Int.mul_le_mul_of_nonneg_left (show x ≤ 1073741823 by omega) (Int.le_of_lt positive)
  omega

theorem infOuEgal_spec {a b : Array Int} {v : Value}
    (h : Fn prt "NoyauSomme::infOuEgal" [.vector a, .vector b] (.success v)) :
    v = .truth (decide (value a.toList ≤ value b.toList)) := by
  open_fn h "NoyauSomme::infOuEgal"
  obtain ⟨count, longest, final, ⟨n, _, rfl, loop⟩, ⟨_, _, shape, isValid⟩, sign,
    ⟨_, _, shape', look⟩, s, rfl, rfl⟩ := h
  have most : a.size ≤ n.toNat ∧ b.size ≤ n.toNat := by
    rcases longest with ⟨_, same⟩ | ⟨_, same⟩ <;> injection same with same <;> omega
  have kept : ∃ s ok, final = orderState s ok ∧ (ok = true →
      (0 ≤ value (a.toList.take n.toNat) ∧ value (a.toList.take n.toNat) < 1073741824 ^ n.toNat) ∧
      (0 ≤ value (b.toList.take n.toNat) ∧ value (b.toList.take n.toNat) < 1073741824 ^ n.toNat) ∧
      s = order (value (a.toList.take n.toNat)) (value (b.toList.take n.toNat))) := by
    refine Iter.invariant (P := fun i st => ∃ s ok, st = orderState s ok ∧ (ok = true →
      (0 ≤ value (a.toList.take i) ∧ value (a.toList.take i) < 1073741824 ^ i) ∧
      (0 ≤ value (b.toList.take i) ∧ value (b.toList.take i) < 1073741824 ^ i) ∧
      s = order (value (a.toList.take i)) (value (b.toList.take i)))) loop
      ⟨0, true, rfl, fun _ => by simp [value, order]⟩ ?_
    rintro i st after _ ⟨s, ok, rfl, holds⟩ turn
    rcases turn with ⟨stopped, rfl⟩ | ⟨⟨_, _, shape, isValid⟩, x, first, y, second, next⟩
    · refine ⟨s, ok, rfl, fun good => ?_⟩
      obtain ⟨_, _, same, bad⟩ := stopped
      unfold orderState at same
      cases same
      simp [List.lookup, good] at bad
    unfold orderState at shape
    cases shape
    simp [List.lookup] at isValid
    cases read_or_zero first
    cases read_or_zero second
    rcases next with ⟨answer, ⟨_, ⟨_, ⟨_, ⟨previous, ⟨_, _, same, lookSign⟩, rfl⟩, rfl⟩, rfl⟩,
      compared⟩, rfl⟩ | ⟨_, _, _, rfl⟩
    · unfold orderState at same
      cases same
      simp [List.lookup] at lookSign
      subst lookSign
      obtain ⟨⟨lowX, highX⟩, ⟨lowY, highY⟩, rfl⟩ := ordreSuivant_spec compared
      refine ⟨_, true, rfl, fun _ => ?_⟩
      obtain ⟨⟨lowA, highA⟩, ⟨lowB, highB⟩, rfl⟩ := holds isValid
      have positive : (0 : Int) < 1073741824 ^ i := Int.pow_pos (by decide)
      rw [value_take_succ, value_take_succ, Int.pow_succ]
      exact ⟨bounded_step positive lowA highA lowX highX,
        bounded_step positive lowB highB lowY highY,
        (order_step positive lowA highA lowB highB).symm⟩
    · exact ⟨0, false, rfl, fun bad => by cases bad⟩
  obtain ⟨last, ok, rfl, holds⟩ := kept
  unfold orderState at shape shape'
  cases shape
  cases shape'
  simp [List.lookup] at isValid look
  subst look
  obtain ⟨_, _, signed⟩ := holds isValid
  rw [List.take_of_length_le (by simpa using most.1),
    List.take_of_length_le (by simpa using most.2)] at signed
  subst signed
  congr 1
  rw [decide_eq_decide]
  unfold order
  split
  · omega
  · split <;> omega

/-! ### Product -/

def productState (total term : Array Int) (valid : Bool) : Value :=
  .record "NoyauSomme::ProduitEtat"
    [("total", .vector total), ("terme", .vector term), ("valid", .truth valid)]

/-- The next term is the double of this one, when there is a next turn. -/
theorem prochain_spec {t u : Array Int} {more : Bool} {v : Value}
    (h : Fn prt "NoyauSomme::prochain" [.vector t, .vector u, .truth more] v) :
    ∃ u' ok, v = productState t u' ok ∧
      (ok = true → more = true → value u'.toList = 2 * value u.toList) := by
  open_fn h "NoyauSomme::prochain"
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, doubled, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact ⟨u, true, rfl, fun _ bad => by cases bad⟩
  · obtain ⟨r, rfl, twice⟩ := sumDigits_spec doubled
    exact ⟨r, true, rfl, fun _ _ => by omega⟩
  · exact ⟨u, false, rfl, fun bad _ => by cases bad⟩

theorem product_step {t u : Array Int} {bit : Int} {more ok : Bool} {v : Value}
    (h : Fn prt "NoyauSomme::pasProduit" [productState t u ok, .num bit, .truth more] v) :
    ∃ t' u' ok', v = productState t' u' ok' ∧ (ok' = true → ok = true ∧
      value t'.toList = value t.toList + bit * value u.toList ∧
      (more = true → value u'.toList = 2 * value u.toList)) := by
  unfold productState at h
  open_fn h "NoyauSomme::pasProduit"
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, next⟩ | ⟨_, ⟨rfl, ⟨_, added, next⟩ | ⟨_, _, _, rfl⟩⟩ |
    ⟨_, rfl⟩⟩⟩
  · exact ⟨t, u, false, rfl, fun bad => by cases bad⟩
  · obtain ⟨u', ok', rfl, doubled⟩ := prochain_spec next
    exact ⟨t, u', ok', rfl, fun good => ⟨rfl, by simp, doubled good⟩⟩
  · obtain ⟨r, rfl, sum⟩ := sumDigits_spec added
    obtain ⟨u', ok', rfl, doubled⟩ := prochain_spec next
    exact ⟨r, u', ok', rfl, fun good => ⟨rfl, by omega, doubled good⟩⟩
  · exact ⟨t, u, false, rfl, fun bad => by cases bad⟩
  · exact ⟨t, u, false, rfl, fun bad => by cases bad⟩

theorem produit_spec {a b : Array Int} {v : Value}
    (h : Fn prt "NoyauSomme::produit" [.vector a, .vector b] (.success v)) :
    ∃ r : Array Int, v = .vector r ∧ value r.toList = value a.toList * bits b.toList := by
  open_fn h "NoyauSomme::produit"
  obtain ⟨_, final, ⟨n, _, rfl, loop⟩, ⟨_, _, shape, isValid⟩, _, _, shape', look⟩ := h
  have kept : ∃ t u ok, final = productState t u ok ∧ (ok = true →
      value t.toList = value a.toList * bits (b.toList.take b.size) ∧
      (b.size < b.size → value u.toList = value a.toList * 2 ^ b.size)) := by
    refine Iter.invariant (P := fun i st => ∃ t u ok, st = productState t u ok ∧ (ok = true →
      value t.toList = value a.toList * bits (b.toList.take i) ∧
      (i < b.size → value u.toList = value a.toList * 2 ^ i))) loop
      ⟨#[], a, true, rfl, fun _ => by simp [value, bits]⟩ ?_
    rintro i st after within ⟨t, u, ok, rfl, holds⟩
      ⟨_, ⟨_, ⟨_, ⟨digit, found, rfl⟩, rfl⟩, rfl⟩, turn⟩
    have inside : i < b.size := by simpa using within
    obtain ⟨t', u', ok', rfl, grows⟩ := product_step turn
    refine ⟨t', u', ok', rfl, fun good => ?_⟩
    obtain ⟨before, total, doubled⟩ := grows good
    obtain ⟨sofar, term⟩ := holds before
    have term := term inside
    have read : b.toList.getD i 0 = digit := by
      rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, found]
      rfl
    refine ⟨?_, fun following => ?_⟩
    · rw [total, sofar, term, bits_take_succ, read, Int.mul_add, Int.mul_comm digit,
        Int.mul_assoc]
    · rw [doubled (decide_eq_true (by omega)), term, Int.pow_succ, Int.mul_comm 2,
        Int.mul_assoc]
  obtain ⟨t, u, ok, rfl, holds⟩ := kept
  unfold productState at shape shape'
  cases shape
  cases shape'
  simp [List.lookup] at isValid look
  subst look
  obtain ⟨total, _⟩ := holds isValid
  rw [List.take_of_length_le (by simp)] at total
  exact ⟨t, rfl, total⟩

end Pendula.Proof.Pilot.Witness
