import Std

set_option autoImplicit false

namespace Pendula.StockInvariant

structure Reservation (Holder : Type) where
  quantity : Nat
  holder : Holder
  deriving DecidableEq

/-- A finite proof model, not a Pendula collection. Unique keys make each
present reservation count exactly once. List order has no business meaning. -/
structure State (Id Holder : Type) where
  available : Nat
  total : Nat
  entries : List (Id × Reservation Holder)
  unique : entries.Pairwise (fun a b => a.1 ≠ b.1)

variable {Id Holder : Type} [DecidableEq Id]

private def lookup (id : Id) : List (Id × Reservation Holder) → Option (Reservation Holder)
  | [] => none
  | e :: es => if id = e.1 then some e.2 else lookup id es

def State.observe (s : State Id Holder) (id : Id) : Option (Reservation Holder) :=
  lookup id s.entries

private def reserved : List (Id × Reservation Holder) → Nat
  | [] => 0
  | (_, r) :: rest => r.quantity + reserved rest

def State.used (s : State Id Holder) : Nat := s.available + reserved s.entries

/-- Nat represents the nonnegative values. The exact sum is not computed
with I32 machine arithmetic. Slack between the sum and total is allowed. -/
def State.Valid (s : State Id Holder) : Prop :=
  s.total ≤ 2147483647 ∧ s.used ≤ s.total

def State.Frame (before after : State Id Holder) (target : Id) : Prop :=
  after.total = before.total ∧
    ∀ other, other ≠ target → after.observe other = before.observe other

private theorem absent {es : List (Id × Reservation Holder)} {id : Id} :
    lookup id es = none ↔ ∀ e ∈ es, id ≠ e.1 := by
  induction es with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons e es ih =>
    by_cases h : id = e.1
    · rw [lookup, ite_eq_left h]
      exact ⟨(fun impossible => nomatch impossible), fun fresh => (fresh e (.head _) h).elim⟩
    · rw [lookup, ite_eq_right h]
      constructor
      · intro missing k hk
        cases hk with
        | head => exact h
        | tail _ hk => exact ih.mp missing k hk
      · intro fresh
        exact ih.mpr (fun k hk => fresh k (.tail _ hk))

private def erase (id : Id) : List (Id × Reservation Holder) → List (Id × Reservation Holder)
  | [] => []
  | e :: es => if id = e.1 then es else e :: erase id es

private theorem eraseSublist (id : Id) (es : List (Id × Reservation Holder)) :
    (erase id es).Sublist es := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    by_cases h : id = e.1
    · rw [erase, ite_eq_left h]
      exact .cons e (.refl es)
    · rw [erase, ite_eq_right h]
      exact .cons_cons e ih

private theorem eraseLookup (es : List (Id × Reservation Holder)) (target other : Id)
    (hOther : other ≠ target) : lookup other (erase target es) = lookup other es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : target = e.1
    · have hNe : other ≠ e.1 := fun hEq => hOther (hEq.trans h.symm)
      rw [erase, ite_eq_left h, lookup, ite_eq_right hNe]
    · rw [erase, ite_eq_right h, lookup, lookup]
      by_cases hEq : other = e.1
      · rw [ite_eq_left hEq, ite_eq_left hEq]
      · rw [ite_eq_right hEq, ite_eq_right hEq, ih]

private theorem eraseTarget {es : List (Id × Reservation Holder)}
    (unique : es.Pairwise (fun a b => a.1 ≠ b.1)) (target : Id) :
    lookup target (erase target es) = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨fresh, tailUnique⟩ := List.pairwise_cons.mp unique
    by_cases h : target = e.1
    · rw [erase, ite_eq_left h]
      exact absent.mpr (fun k hk hEq => fresh k hk (h.symm.trans hEq))
    · rw [erase, ite_eq_right h, lookup, ite_eq_right h]
      exact ih tailUnique

private theorem eraseQuantity {es : List (Id × Reservation Holder)} {id : Id}
    {r : Reservation Holder} (found : lookup id es = some r) :
    r.quantity + reserved (erase id es) = reserved es := by
  induction es with
  | nil => cases found
  | cons e es ih =>
    rcases e with ⟨key, value⟩
    by_cases h : id = key
    · rw [lookup, ite_eq_left h] at found
      cases found
      rw [erase, ite_eq_left h]
      rfl
    · rw [lookup, ite_eq_right h] at found
      rw [erase, ite_eq_right h]
      simp only [reserved]
      rw [Nat.add_left_comm, ih found]

omit [DecidableEq Id] in
theorem State.availableBound {s : State Id Holder} (valid : s.Valid) :
    s.available ≤ s.total :=
  Nat.le_trans (Nat.le_add_right _ _) valid.2

theorem State.reservationBound {s : State Id Holder} (valid : s.Valid) {id : Id}
    {r : Reservation Holder} (found : s.observe id = some r) : r.quantity ≤ s.total := by
  have remaining := eraseQuantity found
  exact Nat.le_trans (Nat.le_add_right _ _) <|
    Nat.le_trans (Nat.le_of_eq remaining) <|
      Nat.le_trans (Nat.le_add_left _ _) valid.2

inductive Refusal
  | nonPositive
  | identifierTaken
  | insufficient
  | absent
  deriving DecidableEq

def reserve (s : State Id Holder) (id : Id) (request : Int32) (holder : Holder) :
    Except Refusal (State Id Holder) :=
  if request.toInt ≤ 0 then .error .nonPositive
  else if fresh : s.observe id = none then
    if s.available < request.toInt.toNat then .error .insufficient
    else .ok {
      s with
      available := s.available - request.toInt.toNat
      entries := (id, ⟨request.toInt.toNat, holder⟩) :: s.entries
      unique := List.pairwise_cons.mpr ⟨absent.mp fresh, s.unique⟩
    }
  else .error .identifierTaken

def cancel (s : State Id Holder) (id : Id) : Except Refusal (State Id Holder) :=
  match s.observe id with
  | none => .error .absent
  | some r => .ok {
      s with
      available := s.available + r.quantity
      entries := erase id s.entries
      unique := List.Pairwise.sublist (eraseSublist id s.entries) s.unique
    }

def after (before : State Id Holder) : Except Refusal (State Id Holder) → State Id Holder
  | .error _ => before
  | .ok next => next

private theorem unchanged (s : State Id Holder) (target : Id) (valid : s.Valid) :
    s.Valid ∧ s.Frame s target ∧ s.used = s.used :=
  ⟨valid, ⟨rfl, fun _ _ => rfl⟩, rfl⟩

private theorem subAdd {n q : Nat} (fits : q ≤ n) : n - q + q = n := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
    cases n with
    | zero => cases fits
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ fits))

private theorem exactQuantity {n : Int} (positive : ¬ n ≤ 0) : Int.ofNat n.toNat = n := by
  cases n with
  | ofNat _ => rfl
  | negSucc _ => exact (positive (Int.NonNeg.mk _)).elim

theorem res_preserves (s : State Id Holder) (id : Id) (request : Int32) (holder : Holder)
    (valid : s.Valid) :
    let next := after s (reserve s id request holder)
    next.Valid ∧ s.Frame next id ∧ next.used = s.used := by
  unfold reserve
  split
  · exact unchanged s id valid
  · split
    · split
      · exact unchanged s id valid
      · rename_i fits
        have accounting : s.available - request.toInt.toNat +
            (request.toInt.toNat + reserved s.entries) = s.used := by
          rw [← Nat.add_assoc, subAdd (Nat.le_of_not_gt fits)]
          rfl
        refine ⟨⟨valid.1, ?_⟩, ⟨rfl, ?_⟩, accounting⟩
        · exact Nat.le_trans (Nat.le_of_eq accounting) valid.2
        · intro other h
          change lookup other ((id, ⟨request.toInt.toNat, holder⟩) :: s.entries) =
            lookup other s.entries
          rw [lookup, ite_eq_right h]
    · exact unchanged s id valid

theorem ann_preserves (s : State Id Holder) (id : Id) (valid : s.Valid) :
    let next := after s (cancel s id)
    next.Valid ∧ s.Frame next id ∧ next.used = s.used := by
  unfold cancel
  cases found : s.observe id with
  | none => exact unchanged s id valid
  | some r =>
    have accounting : s.available + r.quantity + reserved (erase id s.entries) = s.used := by
      rw [Nat.add_assoc, eraseQuantity found]
      rfl
    refine ⟨⟨valid.1, ?_⟩, ⟨rfl, ?_⟩, accounting⟩
    · exact Nat.le_trans (Nat.le_of_eq accounting) valid.2
    · exact fun other h => eraseLookup s.entries id other h

theorem res_succes (s : State Id Holder) (id : Id) (request : Int32) (holder : Holder)
    (positive : ¬ request.toInt ≤ 0) (fresh : s.observe id = none)
    (fits : request.toInt.toNat ≤ s.available) :
    ∃ next, reserve s id request holder = .ok next ∧
      next.available + request.toInt.toNat = s.available ∧
      next.observe id = some ⟨request.toInt.toNat, holder⟩ ∧
      (Int.ofNat request.toInt.toNat) = request.toInt := by
  unfold reserve
  rw [ite_eq_right positive, dite_eq_left fresh, ite_eq_right (Nat.not_lt.mpr fits)]
  refine ⟨_, rfl, subAdd fits, ?_, exactQuantity positive⟩
  change lookup id ((id, ⟨request.toInt.toNat, holder⟩) :: s.entries) = _
  rw [lookup, ite_eq_left rfl]

theorem ann_succes (s : State Id Holder) (id : Id) (valid : s.Valid)
    {r : Reservation Holder} (found : s.observe id = some r) :
    ∃ next, cancel s id = .ok next ∧
      next.available = s.available + r.quantity ∧ next.observe id = none ∧
      next.available ≤ s.total := by
  have post := (ann_preserves s id valid).1
  unfold cancel at post ⊢
  rw [found] at post ⊢
  exact ⟨_, rfl, rfl, eraseTarget s.unique id, State.availableBound post⟩

#print axioms State.availableBound
#print axioms State.reservationBound
#print axioms res_preserves
#print axioms ann_preserves
#print axioms res_succes
#print axioms ann_succes

private def before : State Nat Nat :=
  ⟨10, 13, [(2, ⟨2, 82⟩)], by decide⟩

private def refuses (s : State Nat Nat) (outcome : Except Refusal (State Nat Nat))
    (reason : Refusal) : Prop :=
  (match outcome with | .error given => given = reason | .ok _ => False) ∧ after s outcome = s

-- Quantity takes priority on an occupied identifier; an occupied identifier
-- takes priority even when available stock is insufficient.
example : refuses before (reserve before 2 0 82) .nonPositive := ⟨rfl, rfl⟩
example : refuses before (reserve before 1 (-2147483648) 71) .nonPositive := ⟨rfl, rfl⟩
example : refuses before (reserve before 2 11 82) .identifierTaken := ⟨rfl, rfl⟩
example : refuses before (reserve before 2 2 82) .identifierTaken := ⟨rfl, rfl⟩
example : refuses before (reserve before 1 11 71) .insufficient := ⟨rfl, rfl⟩
example : refuses before (cancel before 1) .absent := ⟨rfl, rfl⟩

example : before.Valid ∧ before.used < before.total := by
  unfold State.Valid
  decide

example :
    match reserve before 1 10 71 with
    | .error _ => False
    | .ok next =>
      next.available = 0 ∧ next.observe 1 = some ⟨10, 71⟩ ∧
      next.observe 2 = before.observe 2 ∧ next.observe 3 = none := ⟨rfl, rfl, rfl, rfl⟩

private def nearLimit : State Nat Nat :=
  ⟨2147483646, 2147483647, [(2, ⟨0, 82⟩), (1, ⟨1, 71⟩)], by decide⟩

example : nearLimit.Valid := by
  unfold State.Valid
  decide

example :
    match cancel nearLimit 1 with
    | .error _ => False
    | .ok next =>
      next.available = 2147483647 ∧ next.observe 1 = none ∧
      next.observe 2 = some ⟨0, 82⟩ := ⟨rfl, rfl, rfl⟩

example :
    match cancel nearLimit 2 with
    | .error _ => False
    | .ok next =>
      next.available = nearLimit.available ∧ next.observe 2 = none ∧
      next.observe 1 = nearLimit.observe 1 := ⟨rfl, rfl, rfl⟩

example : ¬ ({ nearLimit with available := 2147483647 } : State Nat Nat).Valid := by
  unfold State.Valid
  decide

private def wrongHolder : State Nat Nat :=
  ⟨0, 13, [(1, ⟨10, 71⟩), (2, ⟨2, 71⟩)], by decide⟩

theorem holder_mutation :
    wrongHolder.Valid ∧ wrongHolder.used = before.used ∧
      wrongHolder.observe 2 = some ⟨2, 71⟩ ∧ before.observe 2 = some ⟨2, 82⟩ ∧
      ¬ before.Frame wrongHolder 1 := by
  refine ⟨?_, rfl, rfl, rfl, fun frame => ?_⟩
  · unfold State.Valid
    decide
  · have changed : wrongHolder.observe 2 ≠ before.observe 2 := by decide
    exact changed (frame.2 2 (by decide))

private def lostReturn : State Nat Nat := ⟨10, 13, [], .nil⟩

theorem missing_restitution :
    lostReturn.Valid ∧ before.Frame lostReturn 2 ∧ lostReturn.used ≠ before.used := by
  refine ⟨?_, ⟨rfl, ?_⟩, by decide⟩
  · unfold State.Valid
    decide
  · intro other distinct
    change none = lookup other [(2, ⟨2, 82⟩)]
    rw [lookup, ite_eq_right distinct]
    rfl

#print axioms holder_mutation
#print axioms missing_restitution

end Pendula.StockInvariant

def main : IO Unit :=
  IO.println s!"{System.Platform.target} : 2C MODEL_ONLY invariant, cadre et contre-exemples"
