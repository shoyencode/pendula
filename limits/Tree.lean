import Pendula.Proof.Model

-- Throwaway prototype, not part of Pendula: a certificate that splits on one inequality at a
-- time, instead of one set of weights per branch of the fully expanded formula.
set_option autoImplicit false

namespace Pendula.Proof

deriving instance DecidableEq for Lin
deriving instance DecidableEq for Row

inductive Tree where
  | dead
  | closed (ns : List Nat)
  | split (r : Row) (yes no : Tree)
  deriving Inhabited, Lean.ToExpr

namespace Tree

def lit? : Formula → Option Bool
  | .lit b => some b
  | .test _ => none
  | .neg _ => none
  | .both _ _ => none
  | .either _ _ => none

def neg' (x : Formula) : Formula :=
  match lit? x with
  | some b => .lit (!b)
  | none => .neg x

def both' (x y : Formula) : Formula :=
  match lit? x with
  | some true => y
  | some false => .lit false
  | none => match lit? y with
    | some true => x
    | some false => .lit false
    | none => .both x y

def either' (x y : Formula) : Formula :=
  match lit? x with
  | some true => .lit true
  | some false => y
  | none => match lit? y with
    | some true => .lit true
    | some false => x
    | none => .either x y

def subst (r : Row) (b : Bool) : Formula → Formula
  | .lit c => .lit c
  | .test s => match decEq s r with | .isTrue _ => .lit b | .isFalse _ => .test s
  | .neg a => neg' (subst r b a)
  | .both x y => both' (subst r b x) (subst r b y)
  | .either x y => either' (subst r b x) (subst r b y)

def conj (path : List Row) : Formula := path.foldr (fun r a => .both (.test r) a) (.lit true)

def check (path : List Row) (f : Formula) : Tree → Bool
  | .dead => match lit? f with
    | some b => !b
    | none => false
  | .closed ns => Formula.check ((conj path).branches true) [ns]
  | .split r y n => check (r :: path) (subst r true f) y && check (r.flip :: path) (subst r false f) n

theorem andFalse' (a : Bool) : false = (a && false) := by cases a <;> rfl
theorem andTrue' (a : Bool) : a = (a && true) := by cases a <;> rfl
theorem orTrue' (a : Bool) : true = (a || true) := by cases a <;> rfl
theorem orFalse' (a : Bool) : a = (a || false) := by cases a <;> rfl

theorem isLit (v : Assignment) (x : Formula) (b : Bool) (h : lit? x = some b) : x.eval v = b := by
  cases x with
  | lit c => exact Option.some.inj h
  | test _ => cases h
  | neg _ => cases h
  | both _ _ => cases h
  | either _ _ => cases h

theorem evalNeg (v : Assignment) (x : Formula) : (neg' x).eval v = !(x.eval v) := by
  unfold neg'
  cases h : lit? x with
  | none => rfl
  | some b => exact congrArg (!·) (isLit v x b h).symm

theorem evalBoth (v : Assignment) (x y : Formula) : (both' x y).eval v = (x.eval v && y.eval v) := by
  unfold both'
  cases hx : lit? x with
  | some b =>
    cases b with
    | true => exact (congrArg (· && y.eval v) (isLit v x _ hx)).symm
    | false => exact (congrArg (· && y.eval v) (isLit v x _ hx)).symm
  | none =>
    cases hy : lit? y with
    | some b =>
      cases b with
      | true => exact (andTrue' _).trans (congrArg (x.eval v && ·) (isLit v y _ hy)).symm
      | false => exact (andFalse' _).trans (congrArg (x.eval v && ·) (isLit v y _ hy)).symm
    | none => rfl

theorem evalEither (v : Assignment) (x y : Formula) : (either' x y).eval v = (x.eval v || y.eval v) := by
  unfold either'
  cases hx : lit? x with
  | some b =>
    cases b with
    | true => exact (congrArg (· || y.eval v) (isLit v x _ hx)).symm
    | false => exact (congrArg (· || y.eval v) (isLit v x _ hx)).symm
  | none =>
    cases hy : lit? y with
    | some b =>
      cases b with
      | true => exact (orTrue' _).trans (congrArg (x.eval v || ·) (isLit v y _ hy)).symm
      | false => exact (orFalse' _).trans (congrArg (x.eval v || ·) (isLit v y _ hy)).symm
    | none => rfl

theorem evalSubst (v : Assignment) (r : Row) (b : Bool) (h : (Formula.test r).eval v = b) (f : Formula) :
    (subst r b f).eval v = f.eval v := by
  induction f with
  | lit c => rfl
  | test s =>
    unfold subst
    cases decEq s r with
    | isTrue e => cases e; exact h.symm
    | isFalse _ => rfl
  | neg a ih => exact (evalNeg v _).trans (congrArg (!·) ih)
  | both x y ix iy => exact (evalBoth v _ _).trans (ix ▸ iy ▸ rfl)
  | either x y ix iy => exact (evalEither v _ _).trans (ix ▸ iy ▸ rfl)

theorem flipEval (r : Row) (v : Assignment) (h : (Formula.test r).eval v = false) :
    (Formula.test r.flip).eval v = true := by
  have h' : ¬ r.lhs.eval v ≤ r.rhs.eval v := of_decide_eq_false h
  apply decide_eq_true
  change (r.rhs.bias + 1 + _) ≤ _
  exact (Nat.succ_add _ _) ▸ Nat.lt_of_not_ge h'

theorem sound (v : Assignment) (t : Tree) : ∀ (path : List Row) (f : Formula),
    check path f t = true → (conj path).eval v = true → f.eval v = false := by
  induction t with
  | dead =>
    intro path f h _
    unfold check at h
    cases hf : lit? f with
    | none => rw [hf] at h; contradiction
    | some b =>
      cases b with
      | false => exact isLit v f _ hf
      | true => rw [hf] at h; contradiction
  | closed ns =>
    intro path f h hp
    have e := Formula.closed (conj path) [ns] h v
    rw [hp] at e
    contradiction
  | split r y n iy iN =>
    intro path f h hp
    change (check (r :: path) (subst r true f) y && check (r.flip :: path) (subst r false f) n) = true at h
    cases hy : check (r :: path) (subst r true f) y with
    | false => rw [hy] at h; contradiction
    | true =>
      rw [hy] at h
      cases hr : (Formula.test r).eval v with
      | true =>
        rw [← evalSubst v r true hr f]
        apply iy _ _ hy
        change ((Formula.test r).eval v && (conj path).eval v) = true
        rw [hr, hp]; rfl
      | false =>
        rw [← evalSubst v r false hr f]
        apply iN _ _ h
        change ((Formula.test r.flip).eval v && (conj path).eval v) = true
        rw [flipEval r v hr, hp]; rfl

theorem empty (f : Formula) (t : Tree) (h : check [] f t = true) : f.Empty :=
  fun v => sound v t [] f h rfl

end Tree
end Pendula.Proof
#print axioms Pendula.Proof.Tree.empty
