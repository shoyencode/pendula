import Pendula.Proof.Auto
set_option autoImplicit false
namespace Pendula.Proof
-- The split only replaces `Formula.branches`: it lists the paths that are left, and each one is
-- then closed exactly as today, by the official kernel or by K/2's `closeBranch`.
inductive Shape where
  | leaf
  | split (yes no : Shape)
  deriving Inhabited
namespace Shape
open Tree
def leaves (path : List Row) (f : Formula) : Shape → Option Formula.Branches
  | .leaf => match lit? f with
    | some b => if b then some [path] else some []
    | none => some [path]
  | .split y n => match Auto.first f with
    | none => none
    | some r => match leaves (r :: path) (subst r true f) y with
      | none => none
      | some a => match leaves (r.flip :: path) (subst r false f) n with
        | none => none
        | some b => some (a ++ b)
theorem memL {α : Type} {x : α} {a : List α} (b : List α) (h : x ∈ a) : x ∈ a ++ b := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih
theorem memR {α : Type} {x : α} (a : List α) {b : List α} (h : x ∈ b) : x ∈ a ++ b := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih
theorem conjBranch (p : List Row) : (conj p).branches true = [p] := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    change List.flatMap (fun x => ((conj p).branches true).map (x ++ ·)) [[r]] = _
    rw [ih]; rfl
theorem closedPath (p : List Row) (ns : List Nat) (h : Formula.check [p] [ns] = true) (v : Assignment) :
    (conj p).eval v = false := by
  apply Formula.closed (conj p) [ns]
  rw [conjBranch]; exact h
theorem sound (v : Assignment) (s : Shape) : ∀ path f bs, leaves path f s = some bs →
    (∀ rs ∈ bs, ∃ ns, Formula.check [rs] [ns] = true) → (conj path).eval v = true → f.eval v = false := by
  induction s with
  | leaf =>
    intro path f bs h each hp
    change (match lit? f with | some b => if b then some [path] else some [] | none => some [path]) = some bs at h
    cases hf : lit? f with
    | none =>
      rw [hf] at h; cases h
      obtain ⟨ns, ok⟩ := each path (List.Mem.head _)
      rw [closedPath path ns ok v] at hp; contradiction
    | some b =>
      cases b with
      | false => exact isLit v f _ hf
      | true =>
        rw [hf] at h; cases h
        obtain ⟨ns, ok⟩ := each path (List.Mem.head _)
        rw [closedPath path ns ok v] at hp; contradiction
  | split y n iy iN =>
    intro path f bs h each hp
    change (match Auto.first f with
      | none => none
      | some r => match leaves (r :: path) (subst r true f) y with
        | none => none
        | some a => match leaves (r.flip :: path) (subst r false f) n with
          | none => none
          | some b => some (a ++ b)) = some bs at h
    cases hf : Auto.first f with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h; dsimp only at h
      cases ha : leaves (r :: path) (subst r true f) y with
      | none => rw [ha] at h; cases h
      | some a =>
        cases hb : leaves (r.flip :: path) (subst r false f) n with
        | none => rw [ha] at h; dsimp only at h; rw [hb] at h; cases h
        | some b =>
          rw [ha] at h; dsimp only at h; rw [hb] at h; cases h
          cases hr : (Formula.test r).eval v with
          | true =>
            rw [← evalSubst v r true hr f]
            refine iy _ _ a ha (fun rs m => each rs (memL _ m)) ?_
            change ((Formula.test r).eval v && (conj path).eval v) = true
            rw [hr, hp]; rfl
          | false =>
            rw [← evalSubst v r false hr f]
            refine iN _ _ b hb (fun rs m => each rs (memR _ m)) ?_
            change ((Formula.test r.flip).eval v && (conj path).eval v) = true
            rw [flipEval r v hr, hp]; rfl
theorem empty (f : Formula) (s : Shape) (bs : Formula.Branches) (h : leaves [] f s = some bs)
    (each : ∀ rs ∈ bs, ∃ ns, Formula.check [rs] [ns] = true) : f.Empty :=
  fun v => sound v s [] f bs h each rfl
end Shape
end Pendula.Proof
#print axioms Pendula.Proof.Shape.empty
