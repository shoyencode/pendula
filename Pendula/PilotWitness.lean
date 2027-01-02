import Pendula.PilotWitnessCompile
import Pendula.PilotWitnessLinear
import Pendula.PilotDecision

/-!
The second of the three links of K/2 is proven: `WitnessLink`, for the program
that runs, `pilotUnit`. A witness that the pilot accepts satisfies its formula.

`ClosureLink` is proven apart, in `PilotClosure.lean`. The parts of the proof:

* `PilotRel.lean`: what a successful run of any function means;
* `PilotWitnessCircuit`, `Machine`, `Run`, `Compile`: the circuit, from a formula
  to the answer of `runCircuit`, given exact atoms;
* `PilotWitnessDigits`, `Arith`, `Linear`: the atoms are exact, that is the
  linear terms are evaluated and compared without error.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-! ### Digits of natural numbers -/

private theorem digits_value (n : Nat) : value ((digits n).map Int.ofNat) = n := by
  rw [digits]
  split
  · rename_i zero
    subst zero
    rfl
  · have smaller : n / radix < n := Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)
    have rest := digits_value (n / radix)
    rw [List.map_cons, value, rest]
    show ((n % 1073741824 : Nat) : Int) + 1073741824 * ((n / 1073741824 : Nat) : Int) = n
    omega
termination_by n



private theorem bitsLE_succ (width n : Nat) :
    bitsLE (width + 1) n = bitsLE width n ++ [if n.testBit width then 1 else 0] := by
  simp [bitsLE, List.range_succ]

private theorem bitsLE_value (width n : Nat) :
    bits ((bitsLE width n).map Int.ofNat) = (n % 2 ^ width : Nat) := by
  induction width with
  | zero => simp [bitsLE, bits, Nat.mod_one]
  | succ w ih =>
    have length : ((bitsLE w n).map Int.ofNat).length = w := by simp [bitsLE]
    have digit : (if n.testBit w then 1 else 0) = n / 2 ^ w % 2 := by
      rw [← Nat.toNat_testBit]
      cases n.testBit w <;> rfl
    rw [bitsLE_succ, digit, List.map_append, bits_append, ih, Nat.mod_pow_succ, length]
    simp [bits]

/-! ### The arguments that the pilot builds -/

/-- The private `digitWidth` of the pilot, restated. -/
def digitWidth' (xs : List (List Nat)) : Nat :=
  xs.foldl (fun bound ds => max bound ds.length) 1

/-- The private `paddedDigits` of the pilot, restated. -/
def paddedDigits' (width : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (width - xs.length) 0

/-- The private `natResult` of the pilot, restated. -/
def natResult' : Value → Work Nat
  | .success (.vector items) => do
    unless items.all (fun n => 0 ≤ n && n.toNat < radix) do throw "NAT_DIGIT_SHAPE"
    return fromDigits (items.toList.map Int.toNat)
  | .failure reason => throw ("NAT_DIGIT_" ++ reason)
  | _ => throw "NAT_DIGIT_RESULT"

/-- `evalLin` of the pilot, restated with the helpers that are visible here. -/
def evalLin' (unit : UnitK) (term : Lin) (values : Assignment) : Work Nat := do
  let pairs := term.coeff.zip values
  let coeffs := pairs.map (digits ∘ Prod.fst)
  let width := digitWidth' coeffs
  unless pairs.length ≤ maxSlots && width * pairs.length ≤ maxVectorItems do throw "VECTOR_LIMIT"
  let coefficients := coeffs.flatMap (paddedDigits' width)
  let valuation := pairs.flatMap fun (_, v) => bitsLE 32 v
  natResult' (← called unit "KernelWitness::scalar"
    [vectorValue (digits term.bias), vectorValue coefficients, vectorValue valuation,
      .num (Int.ofNat width), .num (Int.ofNat pairs.length)])

theorem evalLin_eq : evalLin = evalLin' := by
  rfl

/-- `le` of the pilot, restated in the same way. -/
def le' (unit : UnitK) (a b : Nat) : Work Bool := do
  match ← called unit "KernelSum::lessOrEqual" [vectorValue (digits a), vectorValue (digits b)] with
  | .success (.truth result) => return result
  | .failure reason => throw ("NAT_DIGIT_" ++ reason)
  | _ => throw "NAT_DIGIT_RESULT"

theorem le_eq : le = le' := by
  rfl

/-! ### The atoms are exact -/

private theorem vector_value (xs : List Nat) :
    vectorValue xs = .vector (xs.map Int.ofNat).toArray := rfl

private theorem value_nat (n : Nat) :
    value ((digits n).map Int.ofNat).toArray.toList = n := by
  rw [List.toList_toArray, digits_value]

theorem le_exact {a b : Nat} {r : Bool} {budget left : Budget}
    (h : (le pilotUnit a b).run budget = .ok (r, left)) : r = decide (a ≤ b) := by
  rw [le_eq] at h
  unfold le' at h
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  have answered : answer = .success (.truth r) := by
    split at h
    · rw [(run_pure_ok h).1]
    · exact (run_throw_ok h).elim
    · exact (run_throw_ok h).elim
  subst answered
  have call := called_fn (by rfl) ran
  have exact_ := lessOrEqual_spec call
  injection exact_ with exact_
  rw [exact_, value_nat, value_nat]
  simp

private theorem block_append (first rest : List Int) (width k : Nat)
    (length : first.length = width) :
    block (first ++ rest) ((k + 1) * width) width = block rest (k * width) width := by
  unfold block
  have split : (k + 1) * width = first.length + k * width := by
    rw [length, Nat.succ_mul, Nat.add_comm]
  rw [split, List.drop_length_add_append]

/-- With blocks of equal length, the first block comes off the sum. -/
private theorem blocksSum_append (first rest others more : List Int) (width k : Nat)
    (length : first.length = width) (thirtyTwo : others.length = 32) :
    blocksSum (first ++ rest) (others ++ more) width (k + 1) =
      value first * bits others + blocksSum rest more width k := by
  induction k with
  | zero =>
    simp [blocksSum, block, List.take_left' length, List.take_left' thirtyTwo]
  | succ k ih =>
    rw [blocksSum, ih, blocksSum, block_append _ _ _ _ length,
      block_append _ _ _ _ thirtyTwo, Int.add_assoc]

private theorem value_padded (width : Nat) (xs : List Nat) :
    value ((paddedDigits' width xs).map Int.ofNat) = value (xs.map Int.ofNat) := by
  have zeros : ∀ k, value (List.replicate k (0 : Int)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, value, ih]
  unfold paddedDigits'
  rw [List.map_append, value_append, List.map_replicate]
  show _ + _ * value (List.replicate _ (0 : Int)) = _
  rw [zeros]
  simp

private theorem digitWidth_bound (xs : List (List Nat)) (start : Nat) :
    start ≤ xs.foldl (fun bound ds => max bound ds.length) start ∧
      ∀ ds ∈ xs, ds.length ≤ xs.foldl (fun bound ds => max bound ds.length) start := by
  induction xs generalizing start with
  | nil => simp
  | cons ds rest ih =>
    obtain ⟨least, each⟩ := ih (max start ds.length)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) least, fun row member => ?_⟩
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_trans (Nat.le_max_right _ _) least
    · exact each row tail

/-- The sum of the products, coefficient by value. -/
private def products (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map fun p => p.1 * p.2).sum

private theorem blocksSum_pairs (width : Nat) (pairs : List (Nat × Nat))
    (fits : ∀ p ∈ pairs, (digits p.1).length ≤ width ∧ p.2 < 2 ^ 32) :
    blocksSum (((pairs.map (digits ∘ Prod.fst)).flatMap (paddedDigits' width)).map Int.ofNat)
      ((pairs.flatMap fun p => bitsLE 32 p.2).map Int.ofNat) width pairs.length =
      products pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨short, small⟩ := fits p (by simp)
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.length_cons,
      Function.comp_apply]
    rw [blocksSum_append, ih (fun q member => fits q (by simp [member])), value_padded,
      digits_value, bitsLE_value, Nat.mod_eq_of_lt small]
    · simp [products]
    · simp only [List.length_map, paddedDigits', List.length_append, List.length_replicate]
      omega
    · simp [bitsLE]

private theorem eval_products (bias : Nat) (coeff : List Nat) (values : Assignment) :
    Lin.eval ⟨bias, coeff⟩ values = bias + products (coeff.zip values) := by
  induction coeff generalizing values with
  | nil => rfl
  | cons c cs ih =>
    cases values with
    | nil => rfl
    | cons x xs =>
      have step : Lin.eval ⟨bias, c :: cs⟩ (x :: xs) = x * c + Lin.eval ⟨bias, cs⟩ xs := by
        exact Nat.add_left_comm _ _ _
      have next : products ((c :: cs).zip (x :: xs)) = c * x + products (cs.zip xs) := by
        simp [products]
      rw [step, ih, next, Nat.mul_comm]
      omega

theorem evalLin_exact {term : Lin} {values : Assignment} {n : Nat} {budget left : Budget}
    (small : ∀ x ∈ values, x < 2 ^ 32)
    (h : (evalLin pilotUnit term values).run budget = .ok (n, left)) : n = term.eval values := by
  rw [evalLin_eq] at h
  unfold evalLin' at h
  dsimp only at h
  split at h
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  have call := called_fn (by rfl) ran
  unfold natResult' at h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  · exact (run_throw_ok h).elim
  rename_i items
  split at h
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  rename_i shaped
  obtain ⟨rfl, _⟩ := run_pure_ok h
  obtain ⟨r, isVector, total⟩ := scalar_spec call
  cases isVector
  have inRange : ∀ x ∈ items.toList, 0 ≤ x ∧ x.toNat < radix := by
    intro x member
    rw [Array.all_eq_true] at shaped
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
    have := shaped i (by simpa using inside)
    simpa using this
  have read : ∀ xs : List Int, (∀ x ∈ xs, 0 ≤ x ∧ x.toNat < radix) →
      (fromDigits (xs.map Int.toNat) : Int) = value xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro each
      have head := (each x (by simp)).1
      have tail := ih (fun y member => each y (by simp [member]))
      show ((x.toNat + radix * fromDigits (rest.map Int.toNat) : Nat) : Int) =
        x + 1073741824 * value rest
      rw [Int.natCast_add, Int.natCast_mul, tail, Int.toNat_of_nonneg head]
      rfl
  have result := read _ inRange
  rw [total] at result
  simp only [Int.ofNat_eq_natCast, Int.toNat_natCast] at result
  have fits : ∀ p ∈ term.coeff.zip values,
      (digits p.1).length ≤ digitWidth' ((term.coeff.zip values).map (digits ∘ Prod.fst)) ∧
        p.2 < 2 ^ 32 := by
    intro p member
    refine ⟨(digitWidth_bound _ 1).2 _ (List.mem_map.mpr ⟨p, member, rfl⟩), ?_⟩
    exact small _ (List.of_mem_zip member).2
  have sum := blocksSum_pairs _ _ fits
  have bias := digits_value term.bias
  rw [sum, bias] at result
  rw [eval_products]
  omega

/-! ### A formula too large for the circuit -/

private theorem walk_exact {v : Assignment} {atom : Row → Work Bool}
    (exact_ : ∀ row b before after, (atom row).run before = .ok (b, after) →
      b = decide (row.lhs.eval v ≤ row.rhs.eval v))
    (f : Formula) (b : Bool) (before after : Budget)
    (h : (walkFormula atom f).run before = .ok (b, after)) : b = f.eval v := by
  induction f generalizing b before after with
  | lit l =>
    unfold walkFormula at h
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    exact (run_pure_ok h).1.symm
  | test r =>
    unfold walkFormula at h
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    exact exact_ _ _ _ _ h
  | neg a ih =>
    unfold walkFormula at h
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    obtain ⟨x, _, first, h⟩ := run_bind_ok h
    show b = !a.eval v
    rw [← ih _ _ _ first]
    exact (run_pure_ok h).1.symm
  | both l r ihl ihr =>
    unfold walkFormula at h
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    obtain ⟨x, _, first, h⟩ := run_bind_ok h
    have left := ihl _ _ _ first
    show b = (l.eval v && r.eval v)
    rw [← left]
    cases x
    · exact (run_pure_ok h).1.symm
    · exact ihr _ _ _ h
  | either l r ihl ihr =>
    unfold walkFormula at h
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    obtain ⟨x, _, first, h⟩ := run_bind_ok h
    have left := ihl _ _ _ first
    show b = (l.eval v || r.eval v)
    rw [← left]
    cases x
    · exact ihr _ _ _ h
    · exact (run_pure_ok h).1.symm

/-! ### The link -/

/-- **`WitnessLink`**: a witness that the pilot accepts satisfies the formula. -/
theorem witnessLink : WitnessLink pilotUnit := by
  intro f width values budget left h
  rw [checkWitness_eq] at h
  unfold checkWitness' at h
  split at h
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  rename_i shaped
  have small : ∀ x ∈ values, x < 2 ^ 32 := by
    intro x member
    simp [witnessShape, List.all_eq_true] at shaped
    exact Nat.lt_of_le_of_lt (shaped.2 x member) (by decide)
  unfold checkShaped' at h
  split at h
  · refine (walk_exact (v := values) (fun row b before after tested => ?_) f _ _ _ h).symm
    obtain ⟨x, _, first, tested⟩ := run_bind_ok tested
    obtain ⟨y, _, second, tested⟩ := run_bind_ok tested
    rw [evalLin_exact small first, evalLin_exact small second] at tested
    exact le_exact tested
  obtain ⟨⟨code, atoms⟩, _, translated, h⟩ := run_bind_ok h
  dsimp only at h
  obtain ⟨_, _, _, computes⟩ :=
    compiled values f _ _ _ _ _ _ translated (by simp)
  let ans : Nat → Bool := fun i => match atoms[i]? with
    | some row => decide (row.lhs.eval values ≤ row.rhs.eval values)
    | none => false
  have run := runCircuit_true (ans := ans) (code := code) (fun i b before after tested => by
    split at tested
    · rename_i row found
      obtain ⟨x, _, first, tested⟩ := run_bind_ok tested
      obtain ⟨y, _, second, tested⟩ := run_bind_ok tested
      rw [evalLin_exact small first, evalLin_exact small second] at tested
      simp only [ans, found]
      exact le_exact tested
    · exact (run_throw_ok tested).elim) h
  have known := computes code.toArray [] [] ans (by simp) (fun i row found => by
    simp only [ans, found])
  simp only [List.length_nil, Int.natCast_zero, Int.zero_add] at known
  have stops : ∀ register, next code.toArray ans ((code.length : Int), register) = none := by
    intro register
    have ended : (code.length : Int) < 0 ∨ (code.length : Int) = code.toArray.size :=
      .inr (by simp)
    simp only [next, ite_eq_left ended]
  have same := Reach.unique known run (stops _) (stops _)
  have register : bit (f.eval values) = 1 := (Prod.mk.inj same).2
  cases value_ : f.eval values
  · rw [value_] at register
    cases register
  · rfl

/-- Soundness from the link about closed branches. -/
theorem pilotSound_of_closure (closure : ClosureLink pilotUnit) : PilotSound := by
  refine pilotSound_of_links ?_ witnessLink closure
  exact decisionLink

end Pendula.Proof.Pilot.Witness
