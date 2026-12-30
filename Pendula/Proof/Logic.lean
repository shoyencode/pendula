import Lean.Elab.Deriving.ToExpr

set_option autoImplicit false

namespace Pendula.Proof

-- An I32 input is a natural in [0, 2^32-1], offset by 2^31.
-- Keep positive and negative parts separate in the logical model.
abbrev Assignment := List Nat

structure Lin where
  bias : Nat
  coeff : List Nat
  deriving Inhabited, Lean.ToExpr

namespace Lin

def const (n : Nat) : Lin := ⟨n, []⟩
def var (i : Nat) : Lin := ⟨0, List.replicate i 0 ++ [1]⟩

private def dot : List Nat → Assignment → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, x :: xs => x * a + dot as xs

def eval (a : Lin) (v : Assignment) : Nat := a.bias + dot a.coeff v

private def plus : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: plus as bs

def add (a b : Lin) : Lin := ⟨a.bias + b.bias, plus a.coeff b.coeff⟩

private theorem interchange (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b c, Nat.add_assoc]

private theorem dotPlus (a b v : List Nat) : dot (plus a b) v = dot a v + dot b v := by
  induction a generalizing b v with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      cases v with
      | nil => rfl
      | cons x xs =>
        change x * (a + b) + _ = _
        rw [Nat.mul_add, ih bs xs, interchange]
        rfl

theorem evalAdd (a b : Lin) (v : Assignment) :
    (a.add b).eval v = a.eval v + b.eval v := by
  unfold eval add
  rw [dotPlus, interchange]

private def dominates : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => if b ≤ a then dominates as bs else false

private theorem dotLe (a b v : List Nat) (h : dominates a b = true) :
    dot b v ≤ dot a v := by
  induction a generalizing b v with
  | nil =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons => contradiction
  | cons a as ih =>
    cases b with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      unfold dominates at h
      split at h
      · rename_i le
        cases v with
        | nil => exact Nat.le_refl _
        | cons x xs => exact Nat.add_le_add (Nat.mul_le_mul_left x le) (ih bs xs h)
      · contradiction

def exceeds (a b : Lin) : Bool :=
  if b.bias < a.bias then dominates a.coeff b.coeff else false

private theorem plusWidth (xs ys : List Nat) :
    (plus xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plus]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus]
    | cons y ys =>
      simp only [plus, List.length_cons, ih, Nat.succ_max_succ]

private theorem plusColumn (xs ys : List Nat) (i : Nat) :
    (plus xs ys)[i]?.getD 0 = xs[i]?.getD 0 + ys[i]?.getD 0 := by
  induction xs generalizing ys i with
  | nil => simp [plus]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus]
    | cons y ys => cases i <;> simp [plus, ih]

private theorem dominatesColumns (xs ys : List Nat) :
    dominates xs ys = true ↔ ys.length ≤ xs.length ∧
      ∀ i < ys.length, ys[i]?.getD 0 ≤ xs[i]?.getD 0 := by
  induction ys generalizing xs with
  | nil => simp [dominates]
  | cons y ys ih =>
    cases xs with
    | nil => simp [dominates]
    | cons x xs =>
      by_cases h : y ≤ x
      · simp only [dominates, ite_eq_left h, List.length_cons, Nat.succ_le_succ_iff, ih]
        constructor
        · intro ⟨width, columns⟩
          refine ⟨width, ?_⟩
          intro i inside
          cases i with
          | zero => simpa using h
          | succ i => simpa using columns i (Nat.lt_of_succ_lt_succ inside)
        · intro ⟨width, columns⟩
          refine ⟨width, ?_⟩
          intro i inside
          simpa using columns (i + 1) (Nat.succ_lt_succ inside)
      · rw [dominates, ite_eq_right h]
        constructor
        · intro impossible
          contradiction
        · intro ⟨_, columns⟩
          exact False.elim (h (by simpa using columns 0 (Nat.zero_lt_succ _)))

private theorem exceedsColumns (a b : Lin) :
    a.exceeds b = true ↔ b.bias < a.bias ∧ b.coeff.length ≤ a.coeff.length ∧
      ∀ i < b.coeff.length, b.coeff[i]?.getD 0 ≤ a.coeff[i]?.getD 0 := by
  by_cases h : b.bias < a.bias <;> simp [exceeds, dominatesColumns, h]

theorem impossible (a b : Lin) (v : Assignment) (h : a.exceeds b = true) :
    ¬ a.eval v ≤ b.eval v := by
  unfold exceeds at h
  split at h
  · rename_i lt
    exact Nat.not_le_of_lt (Nat.add_lt_add_of_lt_of_le lt (dotLe _ _ v h))
  · contradiction

end Lin

structure Row where
  lhs : Lin
  rhs : Lin
  deriving Inhabited, Lean.ToExpr

def Row.Holds (r : Row) (v : Assignment) : Prop := r.lhs.eval v ≤ r.rhs.eval v

def Row.flip (r : Row) : Row := ⟨{ r.rhs with bias := r.rhs.bias.succ }, r.lhs⟩

private theorem flipHolds (r : Row) (v : Assignment) (h : ¬ r.Holds v) :
    r.flip.Holds v := by
  unfold Row.Holds Row.flip Lin.eval
  rw [Nat.succ_add]
  exact Nat.lt_of_not_ge h

inductive Formula where
  | lit (b : Bool)
  | test (r : Row)
  | both (a b : Formula)
  | either (a b : Formula)
  | neg (a : Formula)
  deriving Inhabited, Lean.ToExpr

namespace Formula

def eval (v : Assignment) : Formula → Bool
  | .lit b => b
  | .test r => decide (r.lhs.eval v ≤ r.rhs.eval v)
  | .both a b => a.eval v && b.eval v
  | .either a b => a.eval v || b.eval v
  | .neg a => !a.eval v

abbrev Branch := List Row
abbrev Branches := List Branch

private def cross (xs ys : Branches) : Branches :=
  xs.flatMap fun x => ys.map (x ++ ·)

-- Each branch is a conjunction of inequalities. The outer list is a disjunction.
def branches : Formula → Bool → Branches
  | .lit b, want => if b == want then [[]] else []
  | .test r, want => [[if want then r else r.flip]]
  | .neg a, want => a.branches (!want)
  | .both a b, true => cross (a.branches true) (b.branches true)
  | .either a b, false => cross (a.branches false) (b.branches false)
  | .both a b, false => a.branches false ++ b.branches false
  | .either a b, true => a.branches true ++ b.branches true

private def All (v : Assignment) : Branch → Prop
  | [] => True
  | x :: xs => x.Holds v ∧ All v xs

private def SomeBranch (v : Assignment) : Branches → Prop
  | [] => False
  | x :: xs => All v x ∨ SomeBranch v xs

private theorem allAppend {v : Assignment} {xs ys : Branch}
    (x : All v xs) (y : All v ys) : All v (xs ++ ys) := by
  induction xs with
  | nil => exact y
  | cons _ _ ih => exact ⟨x.1, ih x.2⟩

private theorem eitherAppend {v : Assignment} (xs ys : Branches)
    (h : SomeBranch v xs ∨ SomeBranch v ys) : SomeBranch v (xs ++ ys) := by
  induction xs with
  | nil => exact h.elim False.elim id
  | cons _ _ ih =>
    cases h with
    | inl a => exact a.elim Or.inl fun t => Or.inr (ih (.inl t))
    | inr b => exact Or.inr (ih (.inr b))

private theorem someMap {v : Assignment} {x : Branch} {ys : Branches}
    (a : All v x) (b : SomeBranch v ys) : SomeBranch v (ys.map (x ++ ·)) := by
  induction ys with
  | nil => exact False.elim b
  | cons _ _ ih => exact b.elim (fun y => Or.inl (allAppend a y)) (fun t => Or.inr (ih t))

private theorem bothCross {v : Assignment} {xs ys : Branches}
    (a : SomeBranch v xs) (b : SomeBranch v ys) : SomeBranch v (cross xs ys) := by
  induction xs with
  | nil => exact False.elim a
  | cons x xs ih =>
    exact eitherAppend (ys.map (x ++ ·)) (cross xs ys)
      (a.imp (fun h => someMap h b) ih)

private theorem complete (f : Formula) (v : Assignment) (want : Bool)
    (h : f.eval v = want) : SomeBranch v (f.branches want) := by
  induction f generalizing want with
  | lit b =>
    change b = want at h
    subst want
    cases b <;> exact Or.inl True.intro
  | test r =>
    change decide (r.lhs.eval v ≤ r.rhs.eval v) = want at h
    cases want with
    | true =>
      have le : r.lhs.eval v ≤ r.rhs.eval v := of_decide_eq_true h
      exact Or.inl ⟨le, True.intro⟩
    | false =>
      have gt : ¬ r.lhs.eval v ≤ r.rhs.eval v := of_decide_eq_false h
      exact Or.inl ⟨flipHolds r v gt, True.intro⟩
  | neg a ih =>
    apply ih (!want)
    change (!a.eval v) = want at h
    rw [← h]
    cases a.eval v <;> rfl
  | both a b ia ib =>
    change (a.eval v && b.eval v) = want at h
    cases want with
    | true =>
      cases ha : a.eval v <;> rw [ha] at h
      · contradiction
      · exact bothCross (ia true ha) (ib true h)
    | false =>
      apply eitherAppend
      cases ha : a.eval v with
      | false => exact Or.inl (ia false ha)
      | true => rw [ha] at h; exact Or.inr (ib false h)
  | either a b ia ib =>
    change (a.eval v || b.eval v) = want at h
    cases want with
    | false =>
      cases ha : a.eval v <;> rw [ha] at h
      · exact bothCross (ia false ha) (ib false h)
      · contradiction
    | true =>
      apply eitherAppend
      cases ha : a.eval v with
      | true => exact Or.inl (ia true ha)
      | false => rw [ha] at h; exact Or.inr (ib true h)

private def zero : Row := ⟨.const 0, .const 0⟩

private def addCopies (r acc : Row) : Nat → Row
  | 0 => acc
  | n+1 =>
    let t := addCopies r acc n
    ⟨r.lhs.add t.lhs, r.rhs.add t.rhs⟩

private theorem copiesHold (r acc : Row) (n : Nat) (v : Assignment)
    (a : r.Holds v) (b : acc.Holds v) : (addCopies r acc n).Holds v := by
  induction n with
  | zero => exact b
  | succ n ih =>
    change (r.lhs.add (addCopies r acc n).lhs).eval v ≤
      (r.rhs.add (addCopies r acc n).rhs).eval v
    rw [Lin.evalAdd, Lin.evalAdd]
    exact Nat.add_le_add a ih

private def combination : Branch → List Nat → Row
  | [], _ => zero
  | _ :: _, [] => zero
  | r :: rs, n :: ns => addCopies r (combination rs ns) n

private theorem combinationHolds (rs : Branch) (ns : List Nat) (v : Assignment)
    (h : All v rs) : (combination rs ns).Holds v := by
  induction rs generalizing ns with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    cases ns with
    | nil => exact Nat.le_refl _
    | cons n ns => exact copiesHold r _ n v h.1 (ih ns h.2)

abbrev Weights := List (List Nat)

def check : Branches → Weights → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | rs :: rest, ns :: more =>
    let r := combination rs ns
    if r.lhs.exceeds r.rhs then check rest more else false

private def activeRows (rs : Branch) (ns : List Nat) : List (Row × Nat) :=
  (rs.zip ns).filter fun (_, n) => n != 0

private def columnSum (rows : List (Row × Nat)) (f : Row → Nat) : Nat :=
  rows.foldr (fun (r, n) total => n * f r + total) 0

private def columnWidth (rows : List (Row × Nat)) (side : Row → Lin) : Nat :=
  rows.foldr (fun (r, _) width => max (side r).coeff.length width) 0

private theorem copiesSum (r acc : Row) (n : Nat) (f : Row → Nat)
    (add : ∀ a b, f ⟨a.lhs.add b.lhs, a.rhs.add b.rhs⟩ = f a + f b) :
    f (addCopies r acc n) = n * f r + f acc := by
  induction n with
  | zero => simp [addCopies]
  | succ n ih =>
    simp only [addCopies, add, ih, Nat.succ_mul]
    ac_rfl

private theorem copiesWidth (r acc : Row) (n : Nat) (side : Row → Lin)
    (add : ∀ a b, side ⟨a.lhs.add b.lhs, a.rhs.add b.rhs⟩ = (side a).add (side b)) :
    (side (addCopies r acc n)).coeff.length =
      if n = 0 then (side acc).coeff.length else max (side r).coeff.length (side acc).coeff.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (side ⟨r.lhs.add (addCopies r acc n).lhs, r.rhs.add (addCopies r acc n).rhs⟩).coeff.length = _
    rw [add]
    change (Lin.plus (side r).coeff (side (addCopies r acc n)).coeff).length = _
    rw [Lin.plusWidth, ih]
    cases n <;> simp [← Nat.max_assoc]

private theorem combinationSum (rs : Branch) (ns : List Nat) (f : Row → Nat)
    (add : ∀ a b, f ⟨a.lhs.add b.lhs, a.rhs.add b.rhs⟩ = f a + f b)
    (empty : f zero = 0) :
    f (combination rs ns) = columnSum (activeRows rs ns) f := by
  induction rs generalizing ns with
  | nil => simp [combination, columnSum, activeRows, empty]
  | cons r rs ih =>
    cases ns with
    | nil => simp [combination, columnSum, activeRows, empty]
    | cons n ns =>
      rw [combination, copiesSum r _ n f add, ih]
      cases n <;> simp [activeRows, columnSum]

private theorem combinationWidth (rs : Branch) (ns : List Nat) (side : Row → Lin)
    (add : ∀ a b, side ⟨a.lhs.add b.lhs, a.rhs.add b.rhs⟩ = (side a).add (side b))
    (empty : (side zero).coeff = []) :
    (side (combination rs ns)).coeff.length = columnWidth (activeRows rs ns) side := by
  induction rs generalizing ns with
  | nil => simp [combination, columnWidth, activeRows, empty]
  | cons r rs ih =>
    cases ns with
    | nil => simp [combination, columnWidth, activeRows, empty]
    | cons n ns =>
      rw [combination, copiesWidth r _ n side add, ih]
      cases n <;> simp [activeRows, columnWidth]

private def closesByColumns (rs : Branch) (ns : List Nat) : Prop :=
  let rows := activeRows rs ns
  columnSum rows (·.rhs.bias) < columnSum rows (·.lhs.bias) ∧
    columnWidth rows Row.rhs ≤ columnWidth rows Row.lhs ∧
    ∀ i < columnWidth rows Row.rhs,
      columnSum rows (fun r => r.rhs.coeff[i]?.getD 0) ≤
        columnSum rows (fun r => r.lhs.coeff[i]?.getD 0)

theorem checkSingletonColumns (rs : Branch) (ns : List Nat) :
    check [rs] [ns] = true ↔ closesByColumns rs ns := by
  have single : check [rs] [ns] = (combination rs ns).lhs.exceeds (combination rs ns).rhs := by
    simp [check]
  rw [single, Lin.exceedsColumns, closesByColumns]
  have leftBias := combinationSum rs ns (·.lhs.bias) (by intros; rfl) rfl
  have rightBias := combinationSum rs ns (·.rhs.bias) (by intros; rfl) rfl
  have leftWidth := combinationWidth rs ns Row.lhs (by intros; rfl) rfl
  have rightWidth := combinationWidth rs ns Row.rhs (by intros; rfl) rfl
  have leftAt (i : Nat) := combinationSum rs ns (fun r => r.lhs.coeff[i]?.getD 0)
    (fun a b => Lin.plusColumn a.lhs.coeff b.lhs.coeff i) rfl
  have rightAt (i : Nat) := combinationSum rs ns (fun r => r.rhs.coeff[i]?.getD 0)
    (fun a b => Lin.plusColumn a.rhs.coeff b.rhs.coeff i) rfl
  rw [leftBias, rightBias, leftWidth, rightWidth]
  simp only [leftAt, rightAt]

theorem checkColumns (xs : Branches) (ws : Weights) :
    check xs ws = true ↔ xs.length = ws.length ∧
      ∀ p ∈ xs.zip ws, closesByColumns p.1 p.2 := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [check]
  | cons rs xs ih =>
    cases ws with
    | nil => simp [check]
    | cons ns ws =>
      have first : closesByColumns rs ns ↔ (combination rs ns).lhs.exceeds (combination rs ns).rhs = true := by
        rw [← checkSingletonColumns]
        simp [check]
      by_cases h : (combination rs ns).lhs.exceeds (combination rs ns).rhs = true
      · simp [check, h, ih, first]
      · simp [check, h, first]

private theorem excluded (xs : Branches) (ws : Weights) (v : Assignment)
    (ok : check xs ws = true) : ¬ SomeBranch v xs := by
  induction xs generalizing ws with
  | nil => exact id
  | cons rs xs ih =>
    cases ws with
    | nil => contradiction
    | cons ns ws =>
      change (if (combination rs ns).lhs.exceeds (combination rs ns).rhs
        then check xs ws else false) = true at ok
      split at ok
      · rename_i h
        intro possible
        exact possible.elim (fun all => Lin.impossible _ _ v h (combinationHolds rs ns v all))
          (ih ws ok)
      · contradiction

def Empty (f : Formula) : Prop := ∀ v, f.eval v = false

theorem closed (f : Formula) (ws : Weights) (ok : check (f.branches true) ws = true) :
    f.Empty := by
  intro v
  cases h : f.eval v with
  | false => rfl
  | true => exact False.elim (excluded _ ws v ok (complete f v true h))

def Witness (f : Formula) (v : Assignment) : Prop := f.eval v = true

end Formula
end Pendula.Proof
