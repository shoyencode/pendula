import Pendula.Proof.Tree
set_option autoImplicit false
namespace Pendula.Proof
-- Reviewer's variant: the certificate does not name the inequality, the checker takes the first one.
inductive Auto where
  | dead
  | closed (ns : List Nat)
  | split (yes no : Auto)
  deriving Inhabited, Lean.ToExpr
namespace Auto
open Tree
def first : Formula → Option Row
  | .lit _ => none
  | .test r => some r
  | .neg a => first a
  | .both a b | .either a b => match first a with | some r => some r | none => first b
def check (path : List Row) (f : Formula) : Auto → Bool
  | .dead => match lit? f with | some b => !b | none => false
  | .closed ns => Formula.check ((conj path).branches true) [ns]
  | .split y n => match first f with
    | none => false
    | some r => check (r :: path) (subst r true f) y && check (r.flip :: path) (subst r false f) n
def tree (f : Formula) : Auto → Tree
  | .dead => .dead
  | .closed ns => .closed ns
  | .split y n => match first f with
    | none => .dead
    | some r => .split r (tree (subst r true f) y) (tree (subst r false f) n)
theorem agrees (t : Auto) : ∀ path f, check path f t = true → Tree.check path f (tree f t) = true := by
  induction t with
  | dead => intro _ _ h; exact h
  | closed ns => intro _ _ h; exact h
  | split y n iy iN =>
    intro path f h
    unfold check at h; unfold tree
    cases hf : first f with
    | none => rw [hf] at h; contradiction
    | some r =>
      rw [hf] at h
      change (check (r :: path) (subst r true f) y && check (r.flip :: path) (subst r false f) n) = true at h
      change (Tree.check (r :: path) (subst r true f) _ && Tree.check (r.flip :: path) (subst r false f) _) = true
      cases hy : check (r :: path) (subst r true f) y with
      | false => rw [hy] at h; contradiction
      | true => rw [hy] at h; rw [iy _ _ hy, iN _ _ h]; rfl
theorem empty (f : Formula) (t : Auto) (h : check [] f t = true) : f.Empty :=
  Tree.empty f (tree f t) (agrees t [] f h)
end Auto
end Pendula.Proof
#print axioms Pendula.Proof.Auto.empty
