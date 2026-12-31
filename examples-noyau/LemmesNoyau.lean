import Pendula.Proof.Logic

set_option autoImplicit false

namespace NoyauModele

def base : Nat := 1073741824

def addDigit (a b carry : Nat) : Nat × Nat :=
  let s := a + b + carry
  if s ≥ base then (s - base, 1) else (s, 0)

theorem addDigitExact (a b carry : Nat) (ha : a < base) (hb : b < base)
    (hc : carry ≤ 1) :
    (addDigit a b carry).1 + base * (addDigit a b carry).2 = a + b + carry ∧
    (addDigit a b carry).1 < base ∧ (addDigit a b carry).2 ≤ 1 ∧
    a + b + carry ≤ 2147483647 := by
  by_cases h : a + b + carry ≥ base
  <;> simp [addDigit, h]
  <;> simp only [base] at *
  <;> omega

def digitOrder (a b : Nat) : Int :=
  if a < b then -1 else if a > b then 1 else 0

theorem digitOrderExact (a b : Nat) :
    (digitOrder a b = -1 ↔ a < b) ∧
    (digitOrder a b = 1 ↔ a > b) ∧
    (digitOrder a b = 0 ↔ a = b) := by
  unfold digitOrder
  split
  · simp_all
    omega
  · split
    · simp_all
      omega
    · simp_all
      omega

open Pendula.Proof

theorem branchRule (lhs rhs : Lin) (values : Assignment)
    (h : lhs.exceeds rhs = true) : ¬ lhs.eval values ≤ rhs.eval values :=
  Lin.impossible lhs rhs values h

private def coefficient (term : Lin) (i : Nat) : Nat :=
  term.coeff[i]?.getD 0

private def scan (c : Nat → Nat) : Assignment → Nat
  | [] => 0
  | x :: xs => x * c 0 + scan (fun i => c (i + 1)) xs

private theorem scanDot (term : Lin) (v : Assignment) :
    term.eval v = term.bias + scan (coefficient term) v := by
  induction v generalizing term with
  | nil => cases term with | mk b c => cases c <;> rfl
  | cons x xs ih =>
    rcases term with ⟨b, c⟩
    cases c with
    | nil =>
      have tail := ih ⟨0, []⟩
      change 0 + 0 = 0 + scan (fun _ => 0) xs at tail
      change b + 0 = b + (x * 0 + scan (fun _ => 0) xs)
      simp only [Nat.zero_add] at tail
      rw [← tail, Nat.mul_zero, Nat.zero_add]
    | cons a as =>
      have tail := ih ⟨0, as⟩
      change b + (x * a + _) = b + (x * a + scan (coefficient ⟨0, as⟩) xs)
      simpa only [Lin.eval, Nat.zero_add] using
        congrArg (fun n => b + (x * a + n)) tail

private def weighted (pairs : List (Row × Nat)) (f : Row → Nat) : Nat :=
  pairs.foldr (fun (row, weight) total => weight * f row + total) 0

private theorem weightedAdd (pairs : List (Row × Nat)) (f g : Row → Nat) :
    weighted pairs (fun r => f r + g r) = weighted pairs f + weighted pairs g := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [weighted, List.foldr_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    ac_rfl

private theorem weightedMul (pairs : List (Row × Nat)) (x : Nat) (f : Row → Nat) :
    weighted pairs (fun r => x * f r) = x * weighted pairs f := by
  induction pairs with
  | nil => simp [weighted]
  | cons p ps ih =>
    simp only [weighted, List.foldr_cons] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_left_comm p.2 x]

private theorem weightedScan (pairs : List (Row × Nat)) (c : Row → Nat → Nat)
    (v : Assignment) :
    weighted pairs (fun r => scan (c r) v) = scan (fun i => weighted pairs (fun r => c r i)) v := by
  induction v generalizing c with
  | nil => induction pairs <;> simp_all [weighted, scan]
  | cons x xs ih =>
    simp only [scan]
    rw [weightedAdd, weightedMul, ih (fun r i => c r (i + 1))]

private theorem scanLe (c d : Nat → Nat) (v : Assignment) (h : ∀ i, c i ≤ d i) :
    scan c v ≤ scan d v := by
  induction v generalizing c d with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left x (h 0)) (ih _ _ (fun i => h (i + 1)))

private theorem weightedHolds (pairs : List (Row × Nat)) (v : Assignment)
    (h : ∀ p ∈ pairs, p.1.Holds v) :
    weighted pairs (fun r => r.lhs.eval v) ≤ weighted pairs (fun r => r.rhs.eval v) := by
  induction pairs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left p.2 (h p (List.mem_cons_self ..)))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem weightedZero (pairs : List (Row × Nat)) (f : Row → Nat)
    (h : ∀ p ∈ pairs, p.2 ≠ 0 → f p.1 = 0) :
    weighted pairs f = 0 := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change p.2 * f p.1 + weighted ps f = 0
    simp only [tail, Nat.add_zero]
    by_cases zero : p.2 = 0
    · simp [zero]
    · rw [h p (List.mem_cons_self ..) zero, Nat.mul_zero]

theorem excludeByColumns (pairs : List (Row × Nat)) (v : Assignment) (rightWidth : Nat)
    (width : ∀ p ∈ pairs, p.2 ≠ 0 → p.1.rhs.coeff.length ≤ rightWidth)
    (bias : weighted pairs (·.rhs.bias) < weighted pairs (·.lhs.bias))
    (columns : ∀ i < rightWidth,
      weighted pairs (fun r => coefficient r.rhs i) ≤
      weighted pairs (fun r => coefficient r.lhs i)) :
    ¬ (∀ p ∈ pairs, p.1.Holds v) := by
  intro holds
  have evalEq (side : Row → Lin) :
      weighted pairs (fun r => (side r).eval v) =
        weighted pairs (fun r => (side r).bias) +
          scan (fun i => weighted pairs (fun r => coefficient (side r) i)) v := by
    simp only [scanDot, weightedAdd, weightedScan]
  have order := weightedHolds pairs v holds
  rw [evalEq Row.lhs, evalEq Row.rhs] at order
  apply Nat.not_le_of_lt _ order
  apply Nat.add_lt_add_of_lt_of_le bias
  apply scanLe
  intro i
  by_cases inRange : i < rightWidth
  · exact columns i inRange
  · have zero : weighted pairs (fun r => coefficient r.rhs i) = 0 :=
      weightedZero pairs _ fun p member active => by
        have past := Nat.le_trans (width p member active) (Nat.le_of_not_gt inRange)
        simp [coefficient, List.getElem?_eq_none_iff.mpr past]
    rw [zero]
    exact Nat.zero_le _

private inductive Instruction where
  | literal (value : Bool)
  | atom (row : Row)
  | negate
  | jump (when : Bool) (skip : Nat)

private def emit : Formula → List Instruction
  | .lit b => [.literal b]
  | .test r => [.atom r]
  | .neg a => emit a ++ [.negate]
  | .both a b => let right := emit b; emit a ++ .jump false right.length :: right
  | .either a b => let right := emit b; emit a ++ .jump true right.length :: right

private def runSuffix (v : Assignment) (code : List Instruction) (value : Option Bool) :
    Option Bool :=
  match code, value with
  | [], _ => value
  | .literal b :: rest, none => runSuffix v rest (some b)
  | .atom r :: rest, none => runSuffix v rest (some (Formula.eval v (.test r)))
  | .negate :: rest, some b => runSuffix v rest (some (!b))
  | .jump sense skip :: rest, some b =>
    if skip ≤ rest.length then
      if sense == b then runSuffix v (rest.drop skip) (some b)
      else runSuffix v rest none
    else none
  | _, _ => none
termination_by code.length
decreasing_by all_goals simp only [List.length_cons, List.length_drop]; omega

theorem circuitContinuation (v : Assignment) (f : Formula) (tail : List Instruction) :
    runSuffix v (emit f ++ tail) none = runSuffix v tail (some (f.eval v)) := by
  induction f generalizing tail with
  | lit b => simp [emit, runSuffix, Formula.eval]
  | test r => simp [emit, runSuffix]
  | neg a ih =>
    rw [emit, List.append_assoc, ih]
    simp [runSuffix, Formula.eval]
  | both a b ihA ihB =>
    rw [emit, List.append_assoc]
    simp only [List.cons_append]
    rw [ihA]
    have within : (emit b).length ≤ (emit b ++ tail).length := by simp
    rw [runSuffix, ite_eq_left within]
    cases h : a.eval v
    · simp [h, Formula.eval]
    · simpa [h, Formula.eval] using ihB tail
  | either a b ihA ihB =>
    rw [emit, List.append_assoc]
    simp only [List.cons_append]
    rw [ihA]
    have within : (emit b).length ≤ (emit b ++ tail).length := by simp
    rw [runSuffix, ite_eq_left within]
    cases h : a.eval v
    · simpa [h, Formula.eval] using ihB tail
    · simp [h, Formula.eval]

theorem circuitValue (v : Assignment) (f : Formula) :
    runSuffix v (emit f) none = some (f.eval v) := by
  simpa [runSuffix] using circuitContinuation v f []

private def place : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * place xs

theorem combineDigit (a b carry : Nat) (xs ys zs : List Nat)
    (ha : a < base) (hb : b < base) (hc : carry ≤ 1)
    (tail : place zs = place xs + place ys + (addDigit a b carry).2) :
    place ((addDigit a b carry).1 :: zs) = place (a :: xs) + place (b :: ys) + carry := by
  simp only [place, tail, Nat.mul_add]
  have low := (addDigitExact a b carry ha hb hc).1
  omega

private def addDigits : List Nat → List Nat → Nat → List Nat
  | [], [], carry => [carry]
  | x :: xs, [], carry =>
    (addDigit x 0 carry).1 :: addDigits xs [] (addDigit x 0 carry).2
  | [], y :: ys, carry =>
    (addDigit 0 y carry).1 :: addDigits [] ys (addDigit 0 y carry).2
  | x :: xs, y :: ys, carry =>
    (addDigit x y carry).1 :: addDigits xs ys (addDigit x y carry).2
termination_by xs ys _ => xs.length + ys.length

private def ValidDigits (xs : List Nat) : Prop := ∀ d ∈ xs, d < base

private def preferHigher (low high : Int) : Int :=
  if high = 0 then low else high

private theorem preferHigherAssoc (a b c : Int) :
    preferHigher (preferHigher a b) c = preferHigher a (preferHigher b c) := by
  by_cases h : c = 0 <;> simp [preferHigher, h]

private theorem orderLowHigh (x y lhs rhs : Nat) (hx : x < base) (hy : y < base) :
    digitOrder (x + base * lhs) (y + base * rhs) =
      preferHigher (digitOrder x y) (digitOrder lhs rhs) := by
  rcases Nat.lt_trichotomy lhs rhs with lt | eq | gt
  · have less : x + base * lhs < y + base * rhs := by
      simp only [base] at *
      omega
    simp [digitOrder, preferHigher, lt, less]
  · subst rhs
    simp [digitOrder, preferHigher]
  · have more : y + base * rhs < x + base * lhs := by
      simp only [base] at *
      omega
    simp [digitOrder, preferHigher, gt, more, Nat.not_lt_of_ge (Nat.le_of_lt gt),
      Nat.not_lt_of_ge (Nat.le_of_lt more)]

private def compareDigits : List Nat → List Nat → Int → Int
  | [], [], low => low
  | x :: xs, [], low => compareDigits xs [] (preferHigher low (digitOrder x 0))
  | [], y :: ys, low => compareDigits [] ys (preferHigher low (digitOrder 0 y))
  | x :: xs, y :: ys, low => compareDigits xs ys (preferHigher low (digitOrder x y))
termination_by xs ys _ => xs.length + ys.length

private theorem compareDigitsSpec (xs ys : List Nat) (low : Int)
    (hx : ValidDigits xs) (hy : ValidDigits ys) :
    compareDigits xs ys low = preferHigher low (digitOrder (place xs) (place ys)) := by
  induction xs, ys, low using compareDigits.induct with
  | case1 low => simp [compareDigits, place, digitOrder, preferHigher]
  | case2 x xs low ih =>
    have tail := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy
    have high := orderLowHigh x 0 (place xs) (place []) (hx x (by simp)) (by decide)
    simp only [place, Nat.mul_zero, Nat.add_zero] at high
    rw [compareDigits, tail, preferHigherAssoc]
    simp only [place] at *
    rw [high]
  | case3 y ys low ih =>
    have tail := ih hx (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    have high := orderLowHigh 0 y (place []) (place ys) (by decide) (hy y (by simp))
    simp only [place, Nat.mul_zero, Nat.add_zero] at high
    rw [compareDigits, tail, preferHigherAssoc]
    simp only [place] at *
    rw [high]
  | case4 x xs y ys low ih =>
    have tail := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    rw [compareDigits, tail, preferHigherAssoc]
    simp only [place]
    rw [orderLowHigh x y _ _ (hx x (by simp)) (hy y (by simp))]

theorem compareDigitsLe (xs ys : List Nat) (hx : ValidDigits xs) (hy : ValidDigits ys) :
    compareDigits xs ys 0 ≤ 0 ↔ place xs ≤ place ys := by
  rw [compareDigitsSpec xs ys 0 hx hy]
  unfold preferHigher digitOrder
  split
  · rename_i lt
    simp [Nat.le_of_lt lt]
  · split
    · rename_i gt
      simp [Nat.not_le_of_gt gt]
    · rename_i _ notGreater
      simp [Nat.le_of_not_gt notGreater]

private theorem consValid {x : Nat} {xs : List Nat}
    (head : x < base) (tail : ValidDigits xs) : ValidDigits (x :: xs) := by
  intro d member
  rcases List.mem_cons.mp member with eq | rest
  · simpa [eq] using head
  · exact tail d rest

theorem addDigitsSpec (xs ys : List Nat) (carry : Nat) :
    ValidDigits xs → ValidDigits ys → carry ≤ 1 →
      place (addDigits xs ys carry) = place xs + place ys + carry ∧
      ValidDigits (addDigits xs ys carry) := by
  induction xs, ys, carry using addDigits.induct with
  | case1 carry =>
    intro _ _ hc
    have bound : carry < base := Nat.lt_of_le_of_lt hc (by decide)
    simpa [addDigits, place] using consValid bound (by simp [ValidDigits])
  | case2 x xs carry ih =>
    intro hx _ hc
    have a := addDigitExact x 0 carry (hx x (by simp)) (by decide) hc
    have tail := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (by simp [ValidDigits]) a.2.2.1
    refine ⟨?_, ?_⟩
    · simpa [addDigits, place] using
        combineDigit x 0 carry xs [] (addDigits xs [] (addDigit x 0 carry).2)
          (hx x (by simp)) (by decide) hc tail.1
    · simpa only [addDigits] using consValid a.2.1 tail.2
  | case3 y ys carry ih =>
    intro _ hy hc
    have a := addDigitExact 0 y carry (by decide) (hy y (by simp)) hc
    have tail := ih (by simp [ValidDigits]) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) a.2.2.1
    refine ⟨?_, ?_⟩
    · simpa [addDigits, place] using
        combineDigit 0 y carry [] ys (addDigits [] ys (addDigit 0 y carry).2)
          (by decide) (hy y (by simp)) hc tail.1
    · simpa only [addDigits] using consValid a.2.1 tail.2
  | case4 x xs y ys carry ih =>
    intro hx hy hc
    have a := addDigitExact x y carry (hx x (by simp)) (hy y (by simp)) hc
    have tail := ih
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) a.2.2.1
    refine ⟨?_, ?_⟩
    · simpa [addDigits] using
        combineDigit x y carry xs ys (addDigits xs ys (addDigit x y carry).2)
          (hx x (by simp)) (hy y (by simp)) hc tail.1
    · simpa only [addDigits] using consValid a.2.1 tail.2

theorem addDigitsExact (xs ys : List Nat) (carry : Nat)
    (hx : ValidDigits xs) (hy : ValidDigits ys) (hc : carry ≤ 1) :
    place (addDigits xs ys carry) = place xs + place ys + carry :=
  (addDigitsSpec xs ys carry hx hy hc).1

private def bitValue : List Bool → Nat
  | [] => 0
  | b :: bits => (if b then 1 else 0) + 2 * bitValue bits

private def repeatedDigit (digit carry : Nat) : Nat → Nat × Nat
  | 0 => (carry, 0)
  | n + 1 =>
    let acc := repeatedDigit digit carry n
    let step := addDigit acc.1 digit 0
    (step.1, acc.2 + step.2)

private theorem repeatedDigitSpec (digit carry n : Nat) (hd : digit < base) (hc : carry < base) :
    let result := repeatedDigit digit carry n
    result.1 + base * result.2 = n * digit + carry ∧ result.1 < base ∧ result.2 ≤ n := by
  induction n with
  | zero => simpa [repeatedDigit] using hc
  | succ n ih =>
    let prev := repeatedDigit digit carry n
    let step := addDigit prev.1 digit 0
    have ⟨exactPrev, validPrev, highPrev⟩ := ih
    have ⟨exactStep, validStep, highStep, _⟩ :=
      addDigitExact prev.1 digit 0 validPrev hd (by decide)
    change step.1 + base * (prev.2 + step.2) = (n + 1) * digit + carry ∧
      step.1 < base ∧ prev.2 + step.2 ≤ n + 1
    refine ⟨?_, validStep, Nat.add_le_add highPrev highStep⟩
    rw [Nat.mul_add, Nat.add_comm (base * prev.2), ← Nat.add_assoc,
      exactStep, Nat.add_zero, Nat.succ_mul]
    calc
      prev.1 + digit + base * prev.2 = digit + (prev.1 + base * prev.2) := by ac_rfl
      _ = n * digit + digit + carry := by rw [exactPrev]; ac_rfl

private def scaledDigits (weight : Nat) : List Nat → Nat → List Nat
  | [], carry => [carry]
  | d :: ds, carry =>
    let step := repeatedDigit d carry weight
    step.1 :: scaledDigits weight ds step.2

theorem scaledDigitsSpec (xs : List Nat) (weight carry : Nat) (hw : weight ≤ 256)
    (hx : ValidDigits xs) (hc : carry ≤ 256) :
    place (scaledDigits weight xs carry) = weight * place xs + carry ∧
      ValidDigits (scaledDigits weight xs carry) := by
  induction xs generalizing carry with
  | nil =>
    have bound : carry < base := Nat.lt_of_le_of_lt hc (by decide)
    simpa [scaledDigits, place] using consValid bound (by simp [ValidDigits])
  | cons d ds ih =>
    have hcarry : carry < base := Nat.lt_of_le_of_lt hc (by decide)
    have ⟨exactStep, validStep, highStep⟩ := repeatedDigitSpec d carry weight (hx d (by simp)) hcarry
    let step := repeatedDigit d carry weight
    have ⟨exactTail, validTail⟩ :=
      ih step.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (Nat.le_trans highStep hw)
    change place (step.1 :: scaledDigits weight ds step.2) = _ ∧ _
    refine ⟨?_, consValid validStep validTail⟩
    simp only [place, exactTail, Nat.mul_add]
    rw [Nat.add_comm (base * (weight * place ds)), ← Nat.add_assoc, exactStep]
    rw [Nat.mul_left_comm base weight]
    ac_rfl

private def productDigits : List Bool → List Nat → List Nat → List Nat
  | [], _, total => total
  | b :: bits, term, total =>
    let next := if b then addDigits total term 0 else total
    productDigits bits (addDigits term term 0) next

theorem productDigitsSpec (bits : List Bool) (term total : List Nat)
    (digitsTerm : ValidDigits term) (digitsTotal : ValidDigits total) :
    place (productDigits bits term total) = place total + place term * bitValue bits ∧
    ValidDigits (productDigits bits term total) := by
  induction bits generalizing term total with
  | nil => exact ⟨by simp [productDigits, bitValue], digitsTotal⟩
  | cons b rest ih =>
    have doubled := addDigitsSpec term term 0 digitsTerm digitsTerm (by decide)
    have summed := addDigitsSpec total term 0 digitsTotal digitsTerm (by decide)
    let next := if b then addDigits total term 0 else total
    have validNext : ValidDigits next := by
      cases b
      · exact digitsTotal
      · exact summed.2
    have step := ih (addDigits term term 0) next doubled.2 validNext
    change place (productDigits rest (addDigits term term 0) next) = _ ∧ _
    refine ⟨?_, step.2⟩
    rw [step.1, doubled.1]
    cases b <;>
      simp [next, bitValue, summed.1, Nat.mul_add, Nat.add_mul, Nat.two_mul] <;> ac_rfl

end NoyauModele

#print axioms NoyauModele.addDigitExact
#print axioms NoyauModele.digitOrderExact
#print axioms NoyauModele.combineDigit
#print axioms NoyauModele.addDigitsExact
#print axioms NoyauModele.productDigitsSpec
#print axioms NoyauModele.scaledDigitsSpec
#print axioms NoyauModele.compareDigitsLe
#print axioms NoyauModele.branchRule
#print axioms NoyauModele.excludeByColumns
#print axioms NoyauModele.circuitValue
