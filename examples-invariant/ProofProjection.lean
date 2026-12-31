import ProofStock
import Pendula.Eval

set_option autoImplicit false

namespace Pendula.StockProjection

open StockInvariant Front

variable {Id Holder : Type} [DecidableEq Id]

structure View (Id Holder : Type) where
  target : Id
  observer : Id
  idCode : Id → Int32
  holderCode : Holder → Int32

def View.noCollision (view : View Id Holder) : Prop :=
  view.target ≠ view.observer → (view.idCode view.target).toInt ≠
    (view.idCode view.observer).toInt

private def reading (present : Bool) (quantity holder : Int) : Value :=
  .record "Transitions::Reservation"
    [("presente", .truth present), ("quantite", .num quantity), ("titulaire", .num holder)]

private def observed (code : Holder → Int32) : Option (Reservation Holder) → Value
  | none => reading false 0 0
  | some r => reading true (Int.ofNat r.quantity) (code r.holder).toInt

private def projected (available total : Int) (target observer : Value) : Value :=
  .record "Transitions::Etat"
    [("disponible", .num available), ("total", .num total), ("cible", target),
      ("observation", observer)]

def project (view : View Id Holder) (s : State Id Holder) : Value :=
  projected (Int.ofNat s.available) (Int.ofNat s.total)
    (observed view.holderCode (s.observe view.target))
    (observed view.holderCode (s.observe view.observer))

private def refusal : Refusal → String
  | .nonPositive => "QuantiteNonPositive"
  | .identifierTaken => "IdentifiantPris"
  | .insufficient => "StockInsuffisant"
  | .absent => "ReservationAbsente"

def projectOutcome (view : View Id Holder) : Except Refusal (State Id Holder) → Value
  | .ok s => .success (project view s)
  | .error reason => .failure (refusal reason)

private def observedAfter (view : View Id Holder) (before : State Id Holder)
    (newTarget : Value) : Value :=
  if (view.idCode view.target).toInt = (view.idCode view.observer).toInt then newTarget
  else observed view.holderCode (before.observe view.observer)

private theorem observer_after (view : View Id Holder) (distinct : view.noCollision)
    {before next : State Id Holder} (frame : before.Frame next view.target) :
    observed view.holderCode (next.observe view.observer) =
      observedAfter view before (observed view.holderCode (next.observe view.target)) := by
  unfold observedAfter
  by_cases same : view.observer = view.target
  · rw [ite_eq_left (congrArg (fun id => (view.idCode id).toInt) same.symm), same]
  · rw [ite_eq_right (distinct (fun eq => same eq.symm)), frame.2 view.observer same]

private theorem sub_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Nat.sub_self b]
  exact Nat.sub_le_sub_right h b

private theorem sub_nat {a b : Nat} : Int.ofNat a - Int.ofNat b = Int.subNatNat a b := by
  cases b with
  | succ _ => rfl
  | zero =>
    change Int.ofNat (a + 0) = Int.subNatNat a 0
    rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a), Nat.add_zero, Nat.sub_zero]
    rfl

private theorem ofNatLE {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := by
  change Int.NonNeg (Int.ofNat b - Int.ofNat a) ↔ a ≤ b
  rw [sub_nat]
  constructor
  · intro nonnegative
    unfold Int.subNatNat at nonnegative
    cases h : a - b with
    | zero => exact Nat.le_of_sub_eq_zero h
    | succ _ => rw [h] at nonnegative; cases nonnegative
  · intro bound
    rw [Int.subNatNat_of_sub_eq_zero (sub_zero_of_le bound)]
    exact Int.NonNeg.mk _

private theorem positiveQuantity {n : Int} (positive : ¬ n ≤ 0) : Int.ofNat n.toNat = n := by
  cases n with
  | ofNat _ => rfl
  | negSucc _ => exact (positive (Int.NonNeg.mk _)).elim

private theorem fitsNat {n : Nat} (bound : n ≤ 2147483647) :
    fitsI32 (Int.ofNat n) = true := by
  change (decide ((-2147483648 : Int) ≤ Int.ofNat n) &&
    decide (Int.ofNat n ≤ (2147483647 : Int))) = true
  have lower : (-2147483648 : Int) ≤ Int.ofNat n := Int.NonNeg.mk _
  have upper : Int.ofNat n ≤ (2147483647 : Int) := ofNatLE.mpr bound
  rw [decide_eq_true lower, decide_eq_true upper]
  rfl

theorem projection_fits {s : State Id Holder} (valid : s.Valid) :
    fitsI32 (Int.ofNat s.available) = true ∧ fitsI32 (Int.ofNat s.total) = true ∧
      ∀ id, ∀ {r : Reservation Holder}, s.observe id = some r →
        fitsI32 (Int.ofNat r.quantity) = true := by
  exact ⟨fitsNat (Nat.le_trans (State.availableBound valid) valid.1), fitsNat valid.1,
    fun _ _ found => fitsNat (Nat.le_trans (State.reservationBound valid found) valid.1)⟩

private theorem rejected (view : View Id Holder) {s : State Id Holder}
    {outcome : Except Refusal (State Id Holder)} {reason : Refusal}
    (failure : outcome = .error reason) :
    projectOutcome view outcome = .failure (refusal reason) ∧ after s outcome = s := by
  rw [failure]
  exact ⟨rfl, rfl⟩

theorem res_quantite (view : View Id Holder) (s : State Id Holder) (request : Int32)
    (holder : Holder) (guard : request.toInt ≤ 0) :
    projectOutcome view (reserve s view.target request holder) = .failure "QuantiteNonPositive" ∧
      after s (reserve s view.target request holder) = s := by
  apply rejected (reason := .nonPositive)
  unfold reserve
  rw [ite_eq_left guard]

theorem res_identifiant (view : View Id Holder) (s : State Id Holder) (request : Int32)
    (holder : Holder) (positive : ¬ request.toInt ≤ 0) (taken : s.observe view.target ≠ none) :
    projectOutcome view (reserve s view.target request holder) = .failure "IdentifiantPris" ∧
      after s (reserve s view.target request holder) = s := by
  apply rejected (reason := .identifierTaken)
  unfold reserve
  rw [ite_eq_right positive, dite_eq_right taken]

theorem res_stock (view : View Id Holder) (s : State Id Holder) (request : Int32)
    (holder : Holder) (positive : ¬ request.toInt ≤ 0) (fresh : s.observe view.target = none)
    (unavailable : Int.ofNat s.available < request.toInt) :
    projectOutcome view (reserve s view.target request holder) = .failure "StockInsuffisant" ∧
      after s (reserve s view.target request holder) = s := by
  have quantity := positiveQuantity positive
  change Int.ofNat (s.available + 1) ≤ request.toInt at unavailable
  rw [← quantity] at unavailable
  have insufficient : s.available < request.toInt.toNat := ofNatLE.mp unavailable
  apply rejected (reason := .insufficient)
  unfold reserve
  rw [ite_eq_right positive, dite_eq_left fresh, ite_eq_left insufficient]

theorem ann_absente (view : View Id Holder) (s : State Id Holder)
    (missing : s.observe view.target = none) :
    projectOutcome view (cancel s view.target) = .failure "ReservationAbsente" ∧
      after s (cancel s view.target) = s := by
  apply rejected (reason := .absent)
  unfold cancel
  rw [missing]

theorem res_succes (view : View Id Holder) (distinct : view.noCollision)
    (s : State Id Holder) (valid : s.Valid) (request : Int32) (holder : Holder)
    (positive : ¬ request.toInt ≤ 0) (fresh : s.observe view.target = none)
    (fits : request.toInt ≤ Int.ofNat s.available) :
    let remaining := Int.ofNat s.available - request.toInt
    let newTarget := reading true request.toInt (view.holderCode holder).toInt
    fitsI32 remaining = true ∧
      projectOutcome view (reserve s view.target request holder) =
        .success (projected remaining (Int.ofNat s.total) newTarget
          (observedAfter view s newTarget)) := by
  have quantity := positiveQuantity positive
  rw [← quantity] at fits
  have fitNat := ofNatLE.mp fits
  obtain ⟨next, outcome, _, target, _⟩ :=
    StockInvariant.res_succes s view.target request holder positive fresh fitNat
  have post := res_preserves s view.target request holder valid
  rw [outcome] at post
  change next.Valid ∧ s.Frame next view.target ∧ next.used = s.used at post
  have available : next.available = s.available - request.toInt.toNat := by
    unfold reserve at outcome
    rw [ite_eq_right positive, dite_eq_left fresh, ite_eq_right (Nat.not_lt.mpr fitNat)] at outcome
    cases outcome
    rfl
  have exactRemaining : Int.ofNat next.available = Int.ofNat s.available - request.toInt := by
    calc
      _ = Int.ofNat s.available - Int.ofNat request.toInt.toNat := by
        rw [available, sub_nat, Int.subNatNat_of_sub_eq_zero (sub_zero_of_le fitNat)]
        rfl
      _ = _ := congrArg (Int.ofNat s.available - ·) quantity
  have safe := (projection_fits post.1).1
  rw [exactRemaining] at safe
  refine ⟨safe, ?_⟩
  rw [outcome]
  change Value.success (project view next) = _
  unfold project
  rw [observer_after view distinct post.2.1, target, post.2.1.1, exactRemaining]
  have readingExact : observed view.holderCode (some ⟨request.toInt.toNat, holder⟩) =
      reading true request.toInt (view.holderCode holder).toInt := by
    change reading true (Int.ofNat request.toInt.toNat) (view.holderCode holder).toInt = _
    rw [quantity]
  rw [readingExact]

theorem ann_succes (view : View Id Holder) (distinct : view.noCollision)
    (s : State Id Holder) (valid : s.Valid) {r : Reservation Holder}
    (found : s.observe view.target = some r) :
    let restored := Int.ofNat s.available + Int.ofNat r.quantity
    let newTarget := reading false 0 0
    fitsI32 restored = true ∧
      projectOutcome view (cancel s view.target) =
        .success (projected restored (Int.ofNat s.total) newTarget
          (observedAfter view s newTarget)) := by
  obtain ⟨next, outcome, available, target, bound⟩ :=
    StockInvariant.ann_succes s view.target valid found
  have post := ann_preserves s view.target valid
  rw [outcome] at post
  change next.Valid ∧ s.Frame next view.target ∧ next.used = s.used at post
  have safe := fitsNat (Nat.le_trans bound valid.1)
  rw [available] at safe
  refine ⟨safe, ?_⟩
  rw [outcome]
  change Value.success (project view next) = _
  unfold project
  rw [observer_after view distinct post.2.1, target, post.2.1.1, available]
  rfl

#print axioms projection_fits
#print axioms res_quantite
#print axioms res_identifiant
#print axioms res_stock
#print axioms res_succes
#print axioms ann_absente
#print axioms ann_succes

private def slack : State Nat Nat := ⟨10, 14, [(1, ⟨2, 82⟩), (2, ⟨0, 100⟩)], by decide⟩
private def nearLimit : State Nat Nat := ⟨2147483646, 2147483647, [(1, ⟨1, 71⟩)], by decide⟩
private def empty : State Nat Nat := ⟨0, 0, [], .nil⟩

private def fixtures : List (String × {s : State Nat Nat // s.Valid}) :=
  [("marge", ⟨slack, by unfold State.Valid; decide⟩),
   ("borne", ⟨nearLimit, by unfold State.Valid; decide⟩),
   ("vide", ⟨empty, by unfold State.Valid; decide⟩)]

private def clauseOf (op : String) : Except Refusal (State Nat Nat) → String
  | .error .nonPositive => "res_quantite"
  | .error .identifierTaken => "res_identifiant"
  | .error .insufficient => "res_stock"
  | .error .absent => "ann_absente"
  | .ok _ => if op == "reserver" then "res_succes" else "ann_succes"

private def checkCall (unit : UnitK) (s : State Nat Nat) (view : View Nat Nat)
    (op fixture : String) (extra : List String) (result : Except Refusal (State Nat Nat)) : IO Unit := do
  let args := (project view s).render :: toString (view.idCode view.target).toInt ::
    toString (view.idCode view.observer).toInt :: extra
  let entry := s!"Transitions::{op}"
  let branch := s!"{fixture}, cible={view.target}, observation={view.observer}, args={extra}"
  let context := s!"{System.Platform.target} {entry}::{clauseOf op result} ({branch})"
  let actual ← match unit.run entry args with
    | .error issue => throw <| IO.userError s!"{context} : {issue}"
    | .ok value => pure value
  let expected := projectOutcome view result
  unless actual == expected do
    throw <| IO.userError s!"{context} : {expected.render} attendu, obtenu {actual.render}"

private def checkSource : IO Unit := do
  let path : System.FilePath := System.FilePath.mk "examples-transitions" / "Transitions.pdl"
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes
    | throw <| IO.userError s!"{System.Platform.target} {path} : UTF8"
  let unit ← match (do build [← parseSource path.toString text]) with
    | .error issue => throw <| IO.userError s!"{System.Platform.target} {path} : {issue}"
    | .ok unit => pure unit
  let mut count := 0
  for (label, before) in fixtures do
    let s := before.val
    for target in [1, 2, 3] do
      for observer in [1, 2, 3] do
        let view : View Nat Nat :=
          ⟨target, observer, fun id => Int32.ofNat id - 2, fun holder => Int32.ofNat holder - 100⟩
        let holder := 71
        for request in [(-2147483648 : Int32), 0, 1, 2, 10, 11, 2147483647] do
          checkCall unit s view "reserver" label
            [toString request.toInt, toString (view.holderCode holder).toInt] (reserve s target request holder)
          count := count + 1
        checkCall unit s view "annuler" label [] (cancel s target)
        count := count + 1
  IO.println s!"{System.Platform.target} : 2C K2_DIFFERENTIAL {count} appels"

#eval checkSource

end Pendula.StockProjection
