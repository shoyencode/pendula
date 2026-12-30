import Pendula.PilotClosure.Functions
import Pendula.PilotDecision

/-!
The third link of K/2 is proven: `ClosureLink`, for the program that runs,
`pilotUnit`. A branch that the pilot closes is closed by `Formula.check`.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front Closure

namespace Closure

/-! ### Natural numbers as the pilot receives them -/

private theorem val_zeros (n : Nat) : val (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

private theorem val_digits (n : Nat) : val ((digits n).map Int.ofNat) = n := by
  rw [digits]
  split
  · rename_i zero
    simp [val, zero]
  · rename_i positive
    have tail := val_digits (n / radix)
    rw [List.map_cons, val, tail]
    simp only [base, radix, Int.ofNat_eq_natCast]
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

/-- The private `paddedDigits` of the pilot, restated so that proofs can open it. -/
private def padded (width : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (width - xs.length) 0

/-- The private `digitWidth` of the pilot, restated in the same way. -/
private def widest (xs : List (List Nat)) : Nat :=
  xs.foldl (fun bound ds => max bound ds.length) 1

private theorem widest_bound (xs : List (List Nat)) (start : Nat) :
    start ≤ xs.foldl (fun bound ds => max bound ds.length) start ∧
      ∀ ds ∈ xs, ds.length ≤ xs.foldl (fun bound ds => max bound ds.length) start := by
  induction xs generalizing start with
  | nil => simp
  | cons ds rest ih =>
    have bound := ih (max start ds.length)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) bound.1, fun row member => ?_⟩
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_trans (Nat.le_max_right _ _) bound.1
    · exact bound.2 row tail

/-- The vector that holds the numbers `xs`, each on `width` digits. -/
private def flat (width : Nat) (xs : List Nat) : List Nat :=
  (xs.map digits).flatMap (padded width)

private theorem block_of (width : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, (digits x).length ≤ width) → ∀ (k x : Nat), xs[k]? = some x →
      ((flat width xs).drop (k * width)).take width = padded width (digits x) := by
  intro xs
  induction xs with
  | nil => intro _ k x found; simp at found
  | cons a rest ih =>
    intro fits k x found
    have size : (padded width (digits a)).length = width := by
      have := fits a List.mem_cons_self
      simp only [padded, List.length_append, List.length_replicate]
      omega
    have split : flat width (a :: rest) = padded width (digits a) ++ flat width rest := rfl
    rw [split]
    cases k with
    | zero =>
      simp at found
      subst found
      rw [Nat.zero_mul, List.drop_zero, List.take_left' size]
    | succ k =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' size]
      exact ih (fun y member => fits y (List.mem_cons_of_mem _ member)) k x (by simpa using found)

/-- The weighted sum, as the lists give it. -/
def dot (xs weights : List Nat) : Nat :=
  (xs.zip weights).foldr (fun p sum => p.2 * p.1 + sum) 0

private theorem total_shift (f : Nat → Int) (n : Nat) :
    total f (n + 1) = f 0 + total (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    simp only [total, Int.add_assoc]

private theorem total_congr {f g : Nat → Int} {n : Nat} (same : ∀ k < n, f k = g k) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun k lt => same k (Nat.lt_succ_of_lt lt)), same n (Nat.lt_succ_self n)]

private theorem total_dot (xs weights : List Nat) (length : xs.length = weights.length) :
    total (fun k => (weights[k]?.getD 0 : Int) * (xs[k]?.getD 0 : Int)) weights.length
      = dot xs weights := by
  induction weights generalizing xs with
  | nil => simp [total, dot]
  | cons w weights ih =>
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rw [List.length_cons, total_shift]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [ih xs (by simpa using length)]
      simp [dot]

private theorem total_weighted (width : Nat) (xs weights : List Nat)
    (length : xs.length = weights.length) (fits : ∀ x ∈ xs, (digits x).length ≤ width) :
    total (weighted ((flat width xs).map Int.ofNat).toArray (weights.map Int.ofNat).toArray width)
      weights.length = dot xs weights := by
  rw [← total_dot xs weights length]
  refine total_congr fun k inside => ?_
  have inXs : k < xs.length := by omega
  have found : xs[k]? = some xs[k] := List.getElem?_eq_getElem inXs
  unfold weighted
  rw [List.toList_toArray, ← List.map_drop, ← List.map_take, block_of width xs fits k _ found,
    found]
  simp only [padded, List.map_append, val_append, List.map_replicate, Int.ofNat_zero,
    val_zeros, Int.mul_zero, Int.add_zero, val_digits, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]

/-! ### `compareColumn` -/

/-- The private `columnArgs` of the pilot, restated in the same way. -/
private def args' (lhs rhs weights : List Nat) (strict : Bool) : Work (List Value) := do
  let left := lhs.map digits
  let right := rhs.map digits
  let width := widest (left ++ right)
  unless width * weights.length ≤ maxVectorItems do throw "VECTOR_LIMIT"
  let flatten := fun (side : List (List Nat)) =>
    side.flatMap (padded width)
  return [vectorValue (flatten left), vectorValue (flatten right), vectorValue weights,
    .num (Int.ofNat width), .truth strict]

private theorem compareColumn_eq (unit : UnitK) (lhs rhs weights : List Nat) (strict : Bool) :
    compareColumn unit lhs rhs weights strict = (do
      let args ← args' lhs rhs weights strict
      match ← called unit "NoyauColonnes::comparer" args with
      | .success (.truth result) => return result
      | .failure _ => throw "WEIGHTS_SHAPE"
      | _ => throw "NAT_DIGIT_RESULT") := by
  rfl

private theorem comparer_calls {args : List Value} {v : Value} {budget left : Budget}
    (h : (called pilotUnit "NoyauColonnes::comparer" args).run budget = .ok (v, left)) :
    Calls runtime "NoyauColonnes::comparer" args v := by
  obtain ⟨d, fuel, rest, found, ran⟩ := called_ok h
  have both : ∃ d', pilotUnit.program.find?
        (fun d => !d.constant && d.name.text == "NoyauColonnes::comparer") = some d' ∧
      pilotUnit.program.find? (·.name.text == "NoyauColonnes::comparer") = some d' :=
    ⟨_, rfl, rfl⟩
  obtain ⟨d', filtered, named⟩ := both
  cases found.symm.trans filtered
  exact ⟨d, fuel, d.name, fuel, rest, named, ran⟩

/-- A `true` answer of `compareColumn` orders the two weighted sums. -/
theorem compareColumn_ok {lhs rhs weights : List Nat} {strict : Bool} {budget left : Budget}
    (leftLength : lhs.length = weights.length) (rightLength : rhs.length = weights.length)
    (h : (compareColumn pilotUnit lhs rhs weights strict).run budget = .ok (true, left)) :
    dot rhs weights ≤ dot lhs weights ∧ (strict = true → dot rhs weights < dot lhs weights) := by
  rw [compareColumn_eq] at h
  obtain ⟨args, _, built, h⟩ := run_bind_ok h
  unfold args' at built
  dsimp only at built
  split at built
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok built
    exact (run_throw_ok bad).elim
  obtain ⟨rfl, _⟩ := run_pure_ok built
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  have answered : answer = .success (.truth true) := by
    split at h
    · rw [(run_pure_ok h).1]
    · exact (run_throw_ok h).elim
    · exact (run_throw_ok h).elim
  subst answered
  have ordered := compare_ok (comparer_calls ran)
  have bound := (widest_bound (lhs.map digits ++ rhs.map digits) 1).2
  have leftSum := total_weighted (widest (lhs.map digits ++ rhs.map digits)) lhs weights
    leftLength (fun x member => bound _ (List.mem_append_left _ (List.mem_map_of_mem member)))
  have rightSum := total_weighted (widest (lhs.map digits ++ rhs.map digits)) rhs weights
    rightLength (fun x member => bound _ (List.mem_append_right _ (List.mem_map_of_mem member)))
  have size : (weights.map Int.ofNat).toArray.size = weights.length := by simp
  have width : ∀ n : Nat, (Int.ofNat n).toNat = n := fun _ => rfl
  rw [size, width] at ordered
  unfold flat at leftSum rightSum
  rw [leftSum, rightSum] at ordered
  refine ⟨by omega, fun yes => ?_⟩
  have := ordered.2 yes
  omega

end Closure

namespace Closure

/-! ### The conditions of `Formula.checkSingletonColumns` -/

/- `columnSum` and `columnWidth` of `Semantics.lean` are private; these are the same. -/
private def sumOf (rows : List (Row × Nat)) (f : Row → Nat) : Nat :=
  rows.foldr (fun (r, n) sum => n * f r + sum) 0

private def widthOf (rows : List (Row × Nat)) (side : Row → Lin) : Nat :=
  rows.foldr (fun (r, _) width => max (side r).coeff.length width) 0

private theorem dot_sum (rows : List (Row × Nat)) (f : Row → Nat) :
    dot ((rows.map Prod.fst).map f) (rows.map Prod.snd) = sumOf rows f := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    simp only [dot, sumOf, List.map_cons, List.zip_cons_cons, List.foldr_cons] at ih ⊢
    rw [ih]

private theorem longest_width (side : Row → Lin) (rows : List (Row × Nat)) (start : Nat) :
    (rows.map Prod.fst).foldl (fun w row => max w (side row).coeff.length) start
      = max start (widthOf rows side) := by
  induction rows generalizing start with
  | nil => simp [widthOf]
  | cons p rows ih =>
    rw [List.map_cons, List.foldl_cons, ih, Nat.max_assoc]
    rfl

/-- The loop of `closeBranch`: it ends without a result only if every column passed. -/
private theorem columns_loop {compare : Nat → Work Bool} :
    ∀ (indices : List Nat) (budget left : Budget) (out : Option Bool × Unit),
      (ForIn.forIn indices (none, ()) fun i _ => do
        if (← compare i) = true then pure (ForInStep.yield (none, ()))
        else pure (ForInStep.done (some false, ()))).run budget = .ok (out, left) →
      (out.1 = none ∧ ∀ i ∈ indices, ∃ before after, (compare i).run before = .ok (true, after)) ∨
        out.1 = some false := by
  intro indices
  induction indices with
  | nil =>
    intro budget left out h
    rw [List.forIn_nil] at h
    obtain ⟨rfl, _⟩ := run_pure_ok h
    exact .inl ⟨rfl, by simp⟩
  | cons i rest ih =>
    intro budget left out h
    rw [List.forIn_cons] at h
    obtain ⟨step, _, first, h⟩ := run_bind_ok h
    obtain ⟨answer, _, ran, first⟩ := run_bind_ok first
    cases answer with
    | false =>
      obtain ⟨rfl, _⟩ := run_pure_ok first
      obtain ⟨rfl, _⟩ := run_pure_ok h
      exact .inr rfl
    | true =>
      obtain ⟨rfl, _⟩ := run_pure_ok first
      rcases ih _ _ _ h with ⟨none', each⟩ | stopped
      · refine .inl ⟨none', fun j member => ?_⟩
        rcases List.mem_cons.mp member with rfl | tail
        · exact ⟨_, _, ran⟩
        · exact each j tail
      · exact .inr stopped

end Closure

open Closure in
/-- **`ClosureLink`**: a branch the pilot closes is closed by the Lean checker too. -/
theorem closureLink : ClosureLink pilotUnit := by
  intro rows weights budget left h
  rw [Formula.checkSingletonColumns]
  unfold closeBranch at h
  dsimp only at h
  split at h
  rotate_left
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  generalize selected : (rows.zip weights).filter (fun (_, count) => count != 0) = active at h
  obtain ⟨biased, _, bias, h⟩ := run_bind_ok h
  cases biased with
  | false => cases (run_pure_ok h).1
  | true =>
    split at h
    rotate_left
    · contradiction
    split at h
    · cases (run_pure_ok h).1
    rename_i wide
    obtain ⟨out, _, looped, h⟩ := run_bind_ok h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at looped
    rcases columns_loop _ _ _ _ looped with ⟨none', each⟩ | stopped
    rotate_left
    · rw [stopped] at h
      cases (run_pure_ok h).1
    have lengths : ∀ f : Row → Nat,
        ((active.map Prod.fst).map f).length = (active.map Prod.snd).length := by simp
    have biases := (compareColumn_ok (lengths _) (lengths _) bias).2 rfl
    rw [dot_sum, dot_sum] at biases
    rw [longest_width Row.lhs, longest_width Row.rhs, Nat.zero_max, Nat.zero_max] at wide
    have activeRows : (rows.zip weights).filter (fun (_, count) => count != 0) = active := selected
    subst activeRows
    refine ⟨biases, Nat.le_of_not_lt wide, fun i inside => ?_⟩
    have member : i ∈ List.range' 0 (widthOf ((rows.zip weights).filter
        (fun (_, count) => count != 0)) Row.rhs) := by
      rw [List.mem_range'_1]
      exact ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact inside⟩
    obtain ⟨_, _, column⟩ := each i (by
      rw [longest_width Row.rhs, Nat.zero_max]
      simpa [Std.Legacy.Range.size] using member)
    have ordered := (compareColumn_ok (lengths _) (lengths _) column).1
    rw [dot_sum _ (fun r => r.rhs.coeff[i]?.getD 0),
      dot_sum _ (fun r => r.lhs.coeff[i]?.getD 0)] at ordered
    exact ordered

/-- With `DecisionLink` and `ClosureLink` proven, soundness waits for `WitnessLink` alone. -/
theorem pilotSound_of_witnessLink (witness : WitnessLink pilotUnit) : PilotSound :=
  pilotSound_of_remaining_links witness closureLink

end Pendula.Proof.Pilot
