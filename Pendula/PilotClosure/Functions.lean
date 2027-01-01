import Pendula.PilotClosure.Digits
import Pendula.PilotClosure.Operators
import Pendula.PilotProgram

/-!
What each function of the pilot that compares two weighted sums computes, when a
call of it succeeds. One theorem per function, from the digits upwards.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Closure

open Pendula.Front

/-- The pilot's program, as the evaluator runs it. -/
def runtime : Runtime := ⟨pilotUnit.program, pilotUnit.constants, !pilotUnit.tables.isEmpty⟩

private abbrev Call := Calls runtime

/-- A call that succeeded: the body of the function, found by its name, means the result. -/
theorem body_means {name : String} {args : List Value} {v : Value} {d : Decl Ty}
    (found : pilotUnit.program.find? (·.name.text == name) = some d)
    (h : Calls runtime name args v) :
    Means (Calls runtime) ((d.params.map (·.1.text)).zip args) pilotUnit.constants d.body v := by
  obtain ⟨d', _, _, _, _, found', ran⟩ := h
  cases found.symm.trans found'
  obtain ⟨_, ⟨_, _, body⟩, _⟩ := invoke_ok ran
  exact evaluate_means _ _ _ _ _ body

private def pick {α : Type} (fallback : α) : List α → Nat → α
  | x :: _, 0 => x
  | _ :: rest, n + 1 => pick fallback rest n
  | [], _ => fallback

private def noDecl : Decl Ty := ⟨default, false, [], .i32, [], .node default .i32 (.number 0) []⟩

private abbrev function (index : Nat) : Decl Ty := pick noDecl pilotUnit.program index

/-- Puts in `h` what the body of the function at `index` means. -/
local macro "open_body " index:num h:ident : tactic =>
  `(tactic|
    (replace $h:ident := body_means (d := function $index) rfl $h:ident
     dsimp only [function, pilotUnit, pick] at $h:ident
     simp [Means, MeansAll, MeansBranch, List.lookup, orderedFields, applies_and, applies_or,
       applies_lt, applies_le, applies_gt, applies_ge, guard, List.mapM_cons, List.mapM_nil, List.zip_cons_cons, List.zip_nil_right, and_assoc,
       exists_and_left] at $h:ident))

/-! ### Two digits -/

/-- The record `KernelNat::Nat60`. -/
def pair (low high : Int) : Value :=
  .record "KernelNat::Nat60" [("low", .num low), ("high", .num high)]

/-- `KernelNat::addDigit`. -/
theorem addDigit_ok {a b c w : Value}
    (h : Calls runtime "KernelNat::addDigit" [a, b, c] (.success w)) :
    ∃ x y z low high : Int, a = .num x ∧ b = .num y ∧ c = .num z ∧ w = pair low high ∧
      low + base * high = x + y + z := by
  open_body 9 h
  obtain ⟨⟨x, rfl, -⟩, -, ⟨y, rfl, -⟩, -, ⟨z, rfl, -⟩, -, total, ⟨s, first, second⟩, cases⟩ := h
  obtain ⟨_, _, hx, hy, rfl⟩ := applies_add first
  cases hx; cases hy
  obtain ⟨_, _, hs, hz, rfl⟩ := applies_add second
  cases hs; cases hz
  rcases cases with ⟨-, rfl⟩ | ⟨-, values, ⟨d, subtracted, rfl⟩, result⟩
  · exact ⟨x, y, z, x + y + z, 0, rfl, rfl, rfl, rfl, by simp [base]⟩
  · obtain ⟨_, _, hs, hb, rfl⟩ := applies_sub subtracted
    cases hs; cases hb
    simp [List.lookup] at result
    subst result
    exact ⟨x, y, z, x + y + z - 1073741824, 1, rfl, rfl, rfl, rfl, by simp only [base]; omega⟩

/-- `KernelNat::nextOrder`. -/
theorem nextOrder_ok {a b p w : Value}
    (h : Calls runtime "KernelNat::nextOrder" [a, b, p] (.success w)) :
    ∃ x y : Int, a = .num x ∧ b = .num y ∧ (0 ≤ x ∧ x < base) ∧ (0 ≤ y ∧ y < base) ∧
      ((x < y ∧ w = .num (-1)) ∨ (y < x ∧ w = .num 1) ∨ (x = y ∧ w = p)) := by
  open_body 10 h
  obtain ⟨⟨x, rfl, lowX⟩, ⟨_, eq, highX⟩, ⟨y, rfl, lowY⟩, ⟨_, eq', highY⟩, cases⟩ := h
  cases eq; cases eq'
  refine ⟨x, y, rfl, rfl, ⟨lowX, highX⟩, ⟨lowY, highY⟩, ?_⟩
  rcases cases with ⟨⟨_, e, y', e', le⟩, ⟨⟨_, f, z, f', ge⟩, rfl⟩ | ⟨⟨_, f, z, f', gt⟩, rfl⟩⟩ |
    ⟨⟨_, e, y', e', lt⟩, rfl⟩
  · cases e; cases e'; cases f; cases f'
    exact .inr (.inr ⟨by omega, rfl⟩)
  · cases e; cases e'; cases f; cases f'
    exact .inr (.inl ⟨gt, rfl⟩)
  · cases e; cases e'
    exact .inl ⟨lt, rfl⟩

/-- `KernelNat::nextWeight`: one more digit added to a two-digit number. -/
theorem nextWeight_ok {digit v : Value} {low high : Int}
    (h : Calls runtime "KernelNat::nextWeight" [digit, pair low high] v) :
    ∃ d low' high' : Int, digit = .num d ∧ v = pair low' high' ∧
      low' + base * high' = low + base * high + d := by
  unfold pair at h
  open_body 12 h
  obtain ⟨space, first, cases⟩ := h
  obtain ⟨_, d, e, rfl, rfl⟩ := applies_sub first
  cases e
  refine ⟨d, ?_⟩
  rcases cases with ⟨-, values, ⟨s, added, rfl⟩, result⟩ | ⟨-, values, ⟨s, subtracted, t, ⟨u, added, rfl⟩, rfl⟩, result⟩
  · obtain ⟨_, _, e, e', rfl⟩ := applies_add added
    cases e; cases e'
    simp [List.lookup] at result
    exact ⟨low + d, high, rfl, result, by omega⟩
  · obtain ⟨_, _, e, e', rfl⟩ := applies_sub subtracted
    cases e; cases e'
    obtain ⟨_, _, e, e', rfl⟩ := applies_add added
    cases e; cases e'
    simp [List.lookup] at result
    exact ⟨low - (1073741824 - d), high + 1, rfl, result, by simp only [base]; omega⟩

/-- `KernelScaling::scaleDigit`: `carry + weight * digit`. -/
theorem scaleDigit_ok {x weight carry out : Value}
    (h : Calls runtime "KernelScaling::scaleDigit" [x, weight, carry] (.success out)) :
    ∃ x' w c low high : Int, x = .num x' ∧ weight = .num w ∧ carry = .num c ∧
      out = pair low high ∧ low + base * high = c + w * x' := by
  open_body 26 h
  obtain ⟨⟨x', rfl, -⟩, -, ⟨w, rfl, -⟩, -, ⟨c, rfl, -⟩, -, n, count, nonneg, loop⟩ := h
  cases count
  have done := loop (fun i st => ∃ low high : Int, st = pair low high ∧
      low + base * high = c + i * x')
    ⟨c, 0, rfl, by simp⟩ (fun i st next _ holds called => by
      obtain ⟨low, high, rfl, value⟩ := holds
      obtain ⟨d, low', high', digit, result, sum⟩ := nextWeight_ok called
      cases digit
      refine ⟨low', high', result, ?_⟩
      rw [sum, value, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc])
  obtain ⟨low, high, result, value⟩ := done
  rw [Int.toNat_of_nonneg nonneg] at value
  exact ⟨x', w, c, low, high, rfl, rfl, rfl, result, value⟩

/-! ### Adding two naturals and comparing them -/

/-- `if i < n then vec_get[xs, i] else 0` is the digit at `i`, zero past the end. -/
private theorem element_value {xs : Array Int} {i : Nat} {x : Value}
    (h : xs.size ≤ i ∧ x = .num 0 ∨ i < xs.size ∧ ∃ d, xs[i]? = some d ∧ x = .num d) :
    x = .num (xs.toList[i]?.getD 0) := by
  rw [Array.getElem?_toList]
  rcases h with ⟨past, rfl⟩ | ⟨_, d, found, rfl⟩
  · rw [Array.getElem?_eq_none past]; rfl
  · rw [found]; rfl

/-- The record `KernelSum::State`. -/
def sumState (digits : Array Int) (carry : Int) (valid : Bool) : Value :=
  .record "KernelSum::State"
    [("digits", .vector digits), ("carry", .num carry), ("valid", .truth valid)]

/-- `KernelSum::advance`: one column of an addition. -/
theorem sumStep_ok {x y out : Value} {digits : Array Int} {carry : Int} {valid : Bool}
    (h : Calls runtime "KernelSum::advance" [x, y, sumState digits carry valid] out) :
    (∃ c : Int, out = sumState digits c false) ∨
      (valid = true ∧ ∃ x' y' low high : Int, x = .num x' ∧ y = .num y' ∧
        out = sumState (digits.push low) high true ∧ low + base * high = x' + y' + carry) := by
  unfold sumState at h ⊢
  open_body 27 h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨digit, added, values, built, result⟩ | ⟨_, -, -, rfl⟩⟩
  · exact .inl ⟨carry, rfl⟩
  · obtain ⟨x', y', z, low, high, rfl, rfl, z', rfl, total⟩ := addDigit_ok added
    cases z'
    obtain ⟨_, ⟨l, ⟨_, _, shape, hl⟩, rfl⟩, _, ⟨_, ⟨_, _, shape', hh⟩, rfl⟩, rfl⟩ := built
    cases shape; cases shape'
    simp [List.lookup] at hl hh
    subst hl hh
    simp [List.lookup] at result
    exact .inr ⟨rfl, x', y', low, high, rfl, rfl, result, total⟩
  · exact .inl ⟨carry, rfl⟩

/-- The record `KernelSum::Order`. -/
private def order (sign : Int) (valid : Bool) : Value :=
  .record "KernelSum::Order" [("sign", .num sign), ("valid", .truth valid)]

/-- `sign` compares `left` and `right`, both below `bound`. -/
private def Ordered (sign left right bound : Int) : Prop :=
  (0 ≤ left ∧ left < bound) ∧ (0 ≤ right ∧ right < bound) ∧
    ((sign = -1 ∧ left < right) ∨ (sign = 0 ∧ left = right) ∨ (sign = 1 ∧ right < left))

private theorem Ordered.le_iff {sign left right bound : Int} (h : Ordered sign left right bound) :
    decide (sign ≤ 0) = true ↔ left ≤ right := by
  rcases h with ⟨-, -, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp <;> omega

private theorem Ordered.shift {sign left right bound x y : Int}
    (h : Ordered sign left right bound) (inX : 0 ≤ x ∧ x < base) (inY : 0 ≤ y ∧ y < base) :
    (0 ≤ left + bound * x ∧ left + bound * x < bound * base) ∧
      (0 ≤ right + bound * y ∧ right + bound * y < bound * base) := by
  obtain ⟨l, r, -⟩ := h
  have positive : 0 ≤ bound := by omega
  have step : ∀ value digit : Int, 0 ≤ value ∧ value < bound → 0 ≤ digit ∧ digit < base →
      0 ≤ value + bound * digit ∧ value + bound * digit < bound * base := by
    intro value digit v d
    have low := Int.mul_nonneg positive d.1
    have high := Int.mul_le_mul_of_nonneg_left (show digit ≤ base - 1 by omega) positive
    rw [Int.mul_sub, Int.mul_one] at high
    omega
  exact ⟨step _ _ l inX, step _ _ r inY⟩

private theorem Ordered.lower {sign left right bound x y : Int}
    (h : Ordered sign left right bound) (inX : 0 ≤ x ∧ x < base) (inY : 0 ≤ y ∧ y < base)
    (less : x < y) : Ordered (-1) (left + bound * x) (right + bound * y) (bound * base) := by
  obtain ⟨newLeft, newRight⟩ := h.shift inX inY
  refine ⟨newLeft, newRight, .inl ⟨rfl, ?_⟩⟩
  obtain ⟨l, r, -⟩ := h
  have gap := Int.mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega) (show 0 ≤ bound by omega)
  rw [Int.mul_add, Int.mul_one] at gap
  omega

private theorem Ordered.higher {sign left right bound x y : Int}
    (h : Ordered sign left right bound) (inX : 0 ≤ x ∧ x < base) (inY : 0 ≤ y ∧ y < base)
    (more : y < x) : Ordered 1 (left + bound * x) (right + bound * y) (bound * base) := by
  obtain ⟨newLeft, newRight⟩ := h.shift inX inY
  refine ⟨newLeft, newRight, .inr (.inr ⟨rfl, ?_⟩)⟩
  obtain ⟨l, r, -⟩ := h
  have gap := Int.mul_le_mul_of_nonneg_left (show y + 1 ≤ x by omega) (show 0 ≤ bound by omega)
  rw [Int.mul_add, Int.mul_one] at gap
  omega

private theorem Ordered.same {sign left right bound x y : Int}
    (h : Ordered sign left right bound) (inX : 0 ≤ x ∧ x < base) (inY : 0 ≤ y ∧ y < base)
    (equal : x = y) : Ordered sign (left + bound * x) (right + bound * y) (bound * base) := by
  obtain ⟨newLeft, newRight⟩ := h.shift inX inY
  refine ⟨newLeft, newRight, ?_⟩
  obtain ⟨-, -, cases⟩ := h
  subst equal
  rcases cases with ⟨s, c⟩ | ⟨s, c⟩ | ⟨s, c⟩
  · exact .inl ⟨s, by omega⟩
  · exact .inr (.inl ⟨s, by omega⟩)
  · exact .inr (.inr ⟨s, by omega⟩)

/-- `KernelSum::lessOrEqual`. -/
theorem le_ok {a b : Array Int} {w : Value}
    (h : Calls runtime "KernelSum::lessOrEqual" [.vector a, .vector b] (.success w)) :
    ∃ r : Bool, w = .truth r ∧ (r = true ↔ val a.toList ≤ val b.toList) := by
  open_body 30 h
  obtain ⟨count, longest, final, ⟨n, rfl, nonneg, loop⟩, ⟨_, _, finalShape, finalValid⟩,
    sign, ⟨_, _, finalShape', finalSign⟩, s, rfl, rfl⟩ := h
  have length : n = Int.ofNat (max a.size b.size) := by
    rcases longest with ⟨less, eq⟩ | ⟨more, eq⟩ <;> cases eq
    · rw [Nat.max_eq_right (Nat.le_of_lt less)]; rfl
    · rw [Nat.max_eq_left more]; rfl
  subst length
  have done := loop (fun i st => ∃ (sign : Int) (valid : Bool), st = order sign valid ∧
      (valid = true → Ordered sign (val (a.toList.take i)) (val (b.toList.take i)) (base ^ i)))
    ⟨0, true, rfl, fun _ => ⟨⟨by simp [val], by simp [val]⟩, ⟨by simp [val], by simp [val]⟩,
      .inr (.inl ⟨rfl, by simp [val]⟩)⟩⟩
    (fun i st next _ holds turn => by
      obtain ⟨sign, valid, rfl, ordered⟩ := holds
      unfold order at turn
      rcases turn with ⟨⟨_, _, shape, isValid⟩, x, atX, y, atY, chosen⟩ | ⟨⟨_, _, shape, invalid⟩, rfl⟩
      rotate_left
      · cases shape
        simp [List.lookup] at invalid
        exact ⟨sign, valid, rfl, fun yes => by simp [invalid] at yes⟩
      cases shape
      simp [List.lookup] at isValid
      have before := ordered isValid
      rcases chosen with ⟨digit, ⟨values, built, called⟩, rfl⟩ | ⟨_, -, -, rfl⟩
      rotate_left
      · exact ⟨0, false, rfl, fun impossible => by cases impossible⟩
      obtain ⟨_, ⟨_, ⟨old, ⟨_, _, shape, lookedUp⟩, rfl⟩, rfl⟩, rfl⟩ := built
      cases shape
      simp [List.lookup] at lookedUp
      subst lookedUp
      obtain ⟨x', y', hx, hy, inX, inY, chosen⟩ := nextOrder_ok called
      rw [element_value atX] at hx
      rw [element_value atY] at hy
      cases hx; cases hy
      have step : ∀ sign', digit = .num sign' →
          Ordered sign' (val (a.toList.take i) + base ^ i * a.toList[i]?.getD 0)
            (val (b.toList.take i) + base ^ i * b.toList[i]?.getD 0) (base ^ i * base) →
          ∃ (sign : Int) (valid : Bool),
            Value.record "KernelSum::Order" [("sign", digit), ("valid", .truth true)]
              = order sign valid ∧
            (valid = true → Ordered sign (val (a.toList.take (i + 1)))
              (val (b.toList.take (i + 1))) (base ^ (i + 1))) :=
        fun sign' shape holds => ⟨sign', true, by rw [shape]; rfl, fun _ => by
          rw [val_take_succ, val_take_succ]; exact holds⟩
      rcases chosen with ⟨less, result⟩ | ⟨more, result⟩ | ⟨same, result⟩
      · exact step _ result (before.lower inX inY less)
      · exact step _ result (before.higher inX inY more)
      · exact step _ result (before.same inX inY same))
  obtain ⟨sign', valid, result, ordered⟩ := done
  unfold order at result
  subst result
  cases finalShape; cases finalShape'
  simp [List.lookup] at finalValid finalSign
  subst finalValid finalSign
  have both := ordered rfl
  have size : (Int.ofNat (max a.size b.size)).toNat = max a.size b.size := rfl
  rw [size, List.take_of_length_le (by simpa using Nat.le_max_left a.size b.size),
    List.take_of_length_le (by simpa using Nat.le_max_right a.size b.size)] at both
  exact ⟨_, rfl, both.le_iff⟩

/-- `KernelSum::sumDigits`: the value of the result is the sum of the two values. -/
theorem sumDigits_ok {a b : Array Int} {w : Value}
    (h : Calls runtime "KernelSum::sumDigits" [.vector a, .vector b] (.success w)) :
    ∃ total : Array Int, w = .vector total ∧ val total.toList = val a.toList + val b.toList := by
  open_body 28 h
  obtain ⟨count, longest, final, ⟨n, rfl, nonneg, loop⟩, ⟨_, _, finalShape, finalValid⟩, ending⟩ := h
  have length : n = Int.ofNat (max a.size b.size) := by
    rcases longest with ⟨less, eq⟩ | ⟨more, eq⟩ <;> cases eq
    · rw [Nat.max_eq_right (Nat.le_of_lt less)]; rfl
    · rw [Nat.max_eq_left more]; rfl
  subst length
  have done := loop (fun i st => ∃ (digits : Array Int) (carry : Int) (valid : Bool),
      st = sumState digits carry valid ∧ (valid = true → digits.size = i ∧
        val digits.toList + base ^ i * carry = val (a.toList.take i) + val (b.toList.take i)))
    ⟨#[], 0, true, rfl, fun _ => ⟨rfl, by simp [val]⟩⟩
    (fun i st next _ holds _ x atX _ y atY shape args called => by
      subst shape args
      obtain ⟨digits, carry, valid, rfl, exact⟩ := holds
      rw [element_value atX, element_value atY] at called
      rcases sumStep_ok called with ⟨c, rfl⟩ | ⟨yes, x', y', low, high, hx, hy, rfl, total⟩
      · exact ⟨digits, c, false, rfl, fun impossible => by cases impossible⟩
      cases hx; cases hy
      obtain ⟨size, value⟩ := exact yes
      refine ⟨_, _, true, rfl, fun _ => ⟨by simp [size], ?_⟩⟩
      have shifted := congrArg (base ^ i * ·) total
      simp only [Int.mul_add] at shifted
      rw [Array.toList_push, val_push, val_take_succ, val_take_succ, Array.length_toList, size,
        Int.pow_succ, Int.mul_assoc]
      omega)
  obtain ⟨digits, carry, valid, result, exact⟩ := done
  unfold sumState at result
  subst result
  cases finalShape
  simp [List.lookup] at finalValid
  obtain ⟨size, value⟩ := exact finalValid
  have whole : (Int.ofNat (max a.size b.size)).toNat = max a.size b.size := rfl
  rw [whole] at value size
  rw [List.take_of_length_le (l := a.toList) (by simpa using Nat.le_max_left a.size b.size),
    List.take_of_length_le (l := b.toList) (by simpa using Nat.le_max_right a.size b.size)] at value
  rcases ending with ⟨⟨c, ⟨_, _, shape, found⟩, nonzero⟩, items, ⟨_, _, shape', hd⟩, c', ⟨_, _, shape'', hc⟩, rfl⟩ |
      ⟨⟨c, ⟨_, _, shape, found⟩, zero⟩, _, _, shape', hd⟩
  · cases shape'; cases shape''
    simp [List.lookup] at hd hc
    subst hd hc
    refine ⟨_, rfl, ?_⟩
    rw [Array.toList_push, val_push, Array.length_toList, size]
    exact value
  · cases shape; cases shape'
    simp [List.lookup] at found hd
    subst found hd
    have eq := applies_equal zero
    injection eq with eq
    cases Value.beq_eq _ _ eq.symm
    exact ⟨digits, rfl, by simpa using value⟩

/-! ### Weighted columns -/

/-- `KernelBlocks::blockEnd`: the end of the block. -/
theorem blockEnd_ok {start width length w : Value}
    (h : Calls runtime "KernelBlocks::blockEnd" [start, width, length] (.success w)) :
    ∃ s n : Int, start = .num s ∧ width = .num n ∧ w = .num (s + n) ∧ 0 ≤ s ∧ 0 < n := by
  open_body 0 h
  obtain ⟨-, -, ⟨s, rfl, nonneg⟩, ⟨n, rfl, positive⟩, -, sum⟩ := h
  obtain ⟨_, _, e, e', rfl⟩ := applies_add sum
  cases e; cases e'
  exact ⟨s, n, rfl, rfl, rfl, nonneg, by omega⟩

/-- The record `KernelColumns::State`. -/
def blockState (digits : Array Int) (carry : Int) (valid : Bool) : Value :=
  .record "KernelColumns::State"
    [("digits", .vector digits), ("carry", .num carry), ("valid", .truth valid)]

/-- `KernelColumns::advance`: one digit of `weight * block`. -/
theorem blockStep_ok {x weight out : Value} {digits : Array Int} {carry : Int} {valid : Bool}
    (h : Calls runtime "KernelColumns::advance" [x, weight, blockState digits carry valid] out) :
    (∃ c : Int, out = blockState digits c false) ∨
      (valid = true ∧ ∃ x' w low high : Int, x = .num x' ∧ weight = .num w ∧
        out = blockState (digits.push low) high true ∧ low + base * high = carry + w * x') := by
  unfold blockState at h ⊢
  open_body 34 h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨digit, scaled, values, built, result⟩ | ⟨_, -, -, rfl⟩⟩
  · exact .inl ⟨carry, rfl⟩
  · obtain ⟨x', w, c, low, high, rfl, rfl, c', rfl, total⟩ := scaleDigit_ok scaled
    cases c'
    obtain ⟨_, ⟨l, ⟨_, _, shape, hl⟩, rfl⟩, _, ⟨_, ⟨_, _, shape', hh⟩, rfl⟩, rfl⟩ := built
    cases shape; cases shape'
    simp [List.lookup] at hl hh
    subst hl hh
    simp [List.lookup] at result
    exact .inr ⟨rfl, x', w, low, high, rfl, rfl, result, total⟩
  · exact .inl ⟨carry, rfl⟩

/-- The record `KernelColumns::Column`. -/
def column (digits : Array Int) (cursor : Int) (valid : Bool) : Value :=
  .record "KernelColumns::Column"
    [("digits", .vector digits), ("cursor", .num cursor), ("valid", .truth valid)]

/-- `KernelColumns::advanceColumn`: adds `weight * block` and moves past the block. -/
theorem columnStep_ok {data digits : Array Int} {width cursor : Int} {weight out : Value}
    {valid : Bool}
    (h : Calls runtime "KernelColumns::advanceColumn"
      [.vector data, .num width, weight, column digits cursor valid] out) :
    ∃ (digits' : Array Int) (cursor' : Int) (valid' : Bool), out = column digits' cursor' valid' ∧
      (valid' = true → valid = true ∧ 0 ≤ cursor ∧ 0 < width ∧ cursor' = cursor + width ∧
        ∃ w : Int, weight = .num w ∧ val digits'.toList =
          val digits.toList + w * val ((data.toList.drop cursor.toNat).take width.toNat)) := by
  unfold column at h
  open_body 35 h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨end', ended, chosen⟩ | ⟨_, -, -, rfl⟩⟩
  · exact ⟨digits, cursor, false, rfl, fun impossible => by cases impossible⟩
  rotate_left
  · exact ⟨digits, cursor, false, rfl, fun impossible => by cases impossible⟩
  obtain ⟨_, _, e, e', rfl, nonneg, positive⟩ := blockEnd_ok ended
  cases e; cases e'
  rcases chosen with ⟨-, wide, product, loop, rest⟩ | ⟨zero, rfl⟩
  rotate_left
  · have eq := applies_equal zero
    injection eq with eq
    cases Value.beq_eq _ _ eq.symm
    exact ⟨digits, cursor + width, true, rfl, fun _ =>
      ⟨rfl, nonneg, positive, rfl, 0, rfl, by simp⟩⟩
  have done := loop (fun i st => ∃ (ds : Array Int) (carry : Int) (valid : Bool),
      st = blockState ds carry valid ∧ (valid = true → ds.size = i ∧
        (0 < i → ∃ w : Int, weight = .num w) ∧
        ∀ w : Int, weight = .num w → val ds.toList + base ^ i * carry =
          w * val ((data.toList.drop cursor.toNat).take i)))
    ⟨#[], 0, true, rfl, fun _ => ⟨rfl, by omega, fun w _ => by simp [val]⟩⟩
    (fun i st next _ holds args digit at' sum inside d found same list called => by
      subst same list
      obtain ⟨ds, carry, valid, rfl, exact⟩ := holds
      obtain ⟨_, _, e, e', eq⟩ := applies_add sum
      cases e; cases e'; cases eq
      rcases blockStep_ok called with ⟨c, rfl⟩ | ⟨yes, x', w, low, high, hx, hw, rfl, total⟩
      · exact ⟨ds, c, false, rfl, fun impossible => by cases impossible⟩
      cases hx
      obtain ⟨size, -, value⟩ := exact yes
      refine ⟨_, _, true, rfl, fun _ => ⟨by simp [size], fun _ => ⟨w, hw⟩, fun w' hw' => ?_⟩⟩
      rw [hw] at hw'
      cases hw'
      have digitAt : (data.toList.drop cursor.toNat)[i]?.getD 0 = d := by
        have shift : (cursor + (i : Int)).toNat = cursor.toNat + i := by omega
        rw [List.getElem?_drop, Array.getElem?_toList, ← shift, found]
        rfl
      have shifted := congrArg (base ^ i * ·) total
      simp only [Int.mul_add] at shifted
      rw [Array.toList_push, val_push, val_take_succ, digitAt, Array.length_toList, size,
        Int.pow_succ, Int.mul_assoc, Int.mul_add, ← value w hw]
      have swap : w * (base ^ i * d) = base ^ i * (w * d) := by
        rw [← Int.mul_assoc, Int.mul_comm w, Int.mul_assoc]
      omega)
  obtain ⟨ds, carry, valid, result, exact⟩ := done
  unfold blockState at result
  subst result
  rcases rest with ⟨⟨_, _, shape, isValid⟩, extended, shaped, summed⟩ | ⟨-, rfl⟩
  rotate_left
  · exact ⟨digits, cursor, false, rfl, fun impossible => by cases impossible⟩
  cases shape
  simp [List.lookup] at isValid
  obtain ⟨size, some', value⟩ := exact isValid
  obtain ⟨w, hw⟩ := some' (by omega)
  have value := value w hw
  have whole : ∃ e : Array Int, extended = .vector e ∧
      val e.toList = val ds.toList + base ^ width.toNat * carry := by
    rcases shaped with ⟨-, items, ⟨_, _, shape, hd⟩, c, ⟨_, _, shape', hc⟩, rfl⟩ |
        ⟨⟨c, ⟨_, _, shape, hc⟩, zero⟩, _, _, shape', hd⟩
    · cases shape; cases shape'
      simp [List.lookup] at hd hc
      subst hd hc
      exact ⟨_, rfl, by rw [Array.toList_push, val_push, Array.length_toList, size]⟩
    · cases shape; cases shape'
      simp [List.lookup] at hc hd
      subst hc hd
      have eq := applies_equal zero
      injection eq with eq
      cases Value.beq_eq _ _ eq.symm
      exact ⟨ds, rfl, by simp⟩
  obtain ⟨e, rfl, extendedValue⟩ := whole
  rcases summed with ⟨total, added, rfl⟩ | ⟨_, -, -, rfl⟩
  rotate_left
  · exact ⟨digits, cursor, false, rfl, fun impossible => by cases impossible⟩
  obtain ⟨t, rfl, sumValue⟩ := sumDigits_ok added
  refine ⟨t, cursor + width, true, rfl, fun _ => ⟨rfl, nonneg, positive, rfl, w, hw, ?_⟩⟩
  rw [sumValue, extendedValue, value]

/-- The sum of the first `count` terms. -/
def total (term : Nat → Int) : Nat → Int
  | 0 => 0
  | count + 1 => total term count + term count

/-- What column `k` of `data`, `width` digits wide, weighs. -/
def weighted (data weights : Array Int) (width k : Nat) : Int :=
  weights[k]?.getD 0 * val ((data.toList.drop (k * width)).take width)

/-- The loop of `compare` over one side: a valid end holds the whole weighted sum. -/
private theorem columns_ok {data weights : Array Int} {width : Int} {final : Value}
    (positive : 1 ≤ width)
    (loop : ∀ (P : Nat → Value → Prop), P 0 (column #[] 0 true) →
      (∀ (i : Nat) (state next : Value), i < weights.size → P i state →
        ∀ (args rest tail : List Value) (weight : Value) (w : Int), weights[i]? = some w →
          weight = .num w → tail = [weight, state] → rest = .num width :: tail →
          args = .vector data :: rest →
          Calls runtime "KernelColumns::advanceColumn" args next → P (i + 1) next) →
      P weights.size final) :
    ∃ (digits : Array Int) (cursor : Int) (valid : Bool), final = column digits cursor valid ∧
      (valid = true → val digits.toList = total (weighted data weights width.toNat) weights.size) := by
  have done := loop (fun i state => ∃ (digits : Array Int) (cursor : Int) (valid : Bool),
      state = column digits cursor valid ∧ (valid = true → cursor = i * width ∧
        val digits.toList = total (weighted data weights width.toNat) i))
    ⟨#[], 0, true, rfl, fun _ => ⟨by simp, rfl⟩⟩
    (fun i state next _ holds _ _ _ _ w found isWeight tail rest args called => by
      subst isWeight tail rest args
      obtain ⟨digits, cursor, valid, rfl, exact⟩ := holds
      obtain ⟨digits', cursor', valid', rfl, step⟩ := columnStep_ok called
      refine ⟨digits', cursor', valid', rfl, fun yes => ?_⟩
      obtain ⟨before, -, -, moved, w', same, value⟩ := step yes
      cases same
      obtain ⟨here, sum⟩ := exact before
      refine ⟨by rw [moved, here, Int.natCast_succ, Int.add_mul, Int.one_mul], ?_⟩
      have at' : cursor.toNat = i * width.toNat := by
        rw [here, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]
      rw [value, sum, at']
      simp [total, weighted, found])
  obtain ⟨digits, cursor, valid, result, exact⟩ := done
  exact ⟨digits, cursor, valid, result, fun yes => (exact yes).2⟩

/-- `KernelColumns::compare`: a `true` answer orders the two weighted sums. -/
theorem compare_ok {a b weights : Array Int} {width : Int} {strict : Bool}
    (h : Calls runtime "KernelColumns::compare"
      [.vector a, .vector b, .vector weights, .num width, .truth strict] (.success (.truth true))) :
    total (weighted b weights width.toNat) weights.size
        ≤ total (weighted a weights width.toNat) weights.size ∧
      (strict = true → total (weighted b weights width.toNat) weights.size
        < total (weighted a weights width.toNat) weights.size) := by
  open_body 36 h
  obtain ⟨positive, -, -, -, -, -, -, -, -, -, -, left, leftLoop, right, rightLoop,
    ⟨_, _, leftShape, leftValid⟩, ⟨_, _, rightShape, rightValid⟩,
    ordered, ⟨_, ⟨first, firstDigits, _, ⟨second, secondDigits, rfl⟩, rfl⟩, called⟩, answer⟩ := h
  obtain ⟨leftSum, leftCursor, leftOk, rfl, leftValue⟩ := columns_ok positive leftLoop
  obtain ⟨rightSum, rightCursor, rightOk, rfl, rightValue⟩ := columns_ok positive rightLoop
  unfold column at leftShape rightShape
  cases leftShape; cases rightShape
  simp [List.lookup] at leftValid rightValid
  have leftValue := leftValue leftValid
  have rightValue := rightValue rightValid
  unfold column at firstDigits secondDigits
  rcases answer with ⟨isStrict, rfl⟩ | ⟨isLax, rfl⟩
  · subst isStrict
    rcases firstDigits with ⟨-, _, _, shape, found⟩ | ⟨impossible, -⟩
    rotate_left
    · cases impossible
    rcases secondDigits with ⟨-, _, _, shape', found'⟩ | ⟨impossible, -⟩
    rotate_left
    · cases impossible
    cases shape; cases shape'
    simp [List.lookup] at found found'
    subst found found'
    obtain ⟨r, result, order⟩ := le_ok called
    cases result
    rw [leftValue, rightValue] at order
    simp at order
    exact ⟨by omega, fun _ => order⟩
  · subst isLax
    rcases firstDigits with ⟨impossible, -⟩ | ⟨-, _, _, shape, found⟩
    · cases impossible
    rcases secondDigits with ⟨impossible, -⟩ | ⟨-, _, _, shape', found'⟩
    · cases impossible
    cases shape; cases shape'
    simp [List.lookup] at found found'
    subst found found'
    obtain ⟨r, result, order⟩ := le_ok called
    cases result
    rw [leftValue, rightValue] at order
    simp at order
    exact ⟨order, fun impossible => by cases impossible⟩

end Pendula.Proof.Pilot.Closure
