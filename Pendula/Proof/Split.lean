import Pendula.Proof.Logic

/-!
A case split on one inequality at a time, as an alternative to `Formula.branches`, which
writes every path out.

A `Split` is a shape only: each node splits on the first inequality left in the formula,
so nothing chooses one. `Split.paths` lists the paths that are left, as conjunctions of
inequalities. A path on which the formula is already false is not listed. If weights close
every listed path, the formula is empty (`Split.closed`, or `Split.empty` for a checker
that takes one path at a time).

`match` patterns below are spelled out: overlapping ones bring `Classical.choice` in.
-/

set_option autoImplicit false

namespace Pendula.Proof

deriving instance DecidableEq for Lin
deriving instance DecidableEq for Row

inductive Split where
  | leaf
  | node (yes no : Split)
  deriving Inhabited, Lean.ToExpr

namespace Split

def lit? : Formula → Option Bool
  | .lit b => some b
  | .test _ => none
  | .neg _ => none
  | .both _ _ => none
  | .either _ _ => none

-- `neg'`, `both'` and `either'` remove the literals that `subst` introduces.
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

/-- Replaces the inequality `r` by its value `b`. -/
def subst (r : Row) (b : Bool) : Formula → Formula
  | .lit c => .lit c
  | .test s => match decEq s r with | .isTrue _ => .lit b | .isFalse _ => .test s
  | .neg a => neg' (subst r b a)
  | .both x y => both' (subst r b x) (subst r b y)
  | .either x y => either' (subst r b x) (subst r b y)

/-- The inequality that a node splits on. -/
def first : Formula → Option Row
  | .lit _ => none
  | .test r => some r
  | .neg a => first a
  | .both a b => match first a with | some r => some r | none => first b
  | .either a b => match first a with | some r => some r | none => first b

/-- The paths left by a split of `f` below `path`, or `none` if the split asks for an
inequality where none is left. -/
def paths (path : List Row) (f : Formula) : Split → Option Formula.Branches
  | .leaf => match lit? f with
    | some b => if b then some [path] else some []
    | none => some [path]
  | .node yes no => match first f with
    | none => none
    | some r => match paths (r :: path) (subst r true f) yes with
      | none => none
      | some a => match paths (r.flip :: path) (subst r false f) no with
        | none => none
        | some b => some (a ++ b)

/-- What is left of a budget of nodes, leaves included, after `s`, or `none` if `s` is
larger. It stops where the budget runs out. The checkers and the search are to call it
with `maxTreeNodes` once certificates hold splits (issues 66 and 67). -/
def charge : Split → Nat → Option Nat
  | _, 0 => none
  | s, room + 1 => match s with
    | .leaf => some room
    | .node yes no => match charge yes room with
      | none => none
      | some left => charge no left

private theorem isLit (v : Assignment) (x : Formula) (b : Bool) (h : lit? x = some b) :
    x.eval v = b := by
  cases x with
  | lit c => exact Option.some.inj h
  | test _ => cases h
  | neg _ => cases h
  | both _ _ => cases h
  | either _ _ => cases h

private theorem andFalse' (a : Bool) : false = (a && false) := by cases a <;> rfl
private theorem andTrue' (a : Bool) : a = (a && true) := by cases a <;> rfl
private theorem orTrue' (a : Bool) : true = (a || true) := by cases a <;> rfl
private theorem orFalse' (a : Bool) : a = (a || false) := by cases a <;> rfl

private theorem evalNeg (v : Assignment) (x : Formula) : (neg' x).eval v = !(x.eval v) := by
  unfold neg'
  cases h : lit? x with
  | none => rfl
  | some b => exact congrArg (!·) (isLit v x b h).symm

private theorem evalBoth (v : Assignment) (x y : Formula) :
    (both' x y).eval v = (x.eval v && y.eval v) := by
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

private theorem evalEither (v : Assignment) (x y : Formula) :
    (either' x y).eval v = (x.eval v || y.eval v) := by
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

private theorem evalSubst (v : Assignment) (r : Row) (b : Bool)
    (h : (Formula.test r).eval v = b) (f : Formula) : (subst r b f).eval v = f.eval v := by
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

private theorem flipEval (r : Row) (v : Assignment) (h : (Formula.test r).eval v = false) :
    (Formula.test r.flip).eval v = true := by
  have h' : ¬ r.lhs.eval v ≤ r.rhs.eval v := of_decide_eq_false h
  apply decide_eq_true
  change (r.rhs.bias + 1 + _) ≤ _
  exact (Nat.succ_add _ _) ▸ Nat.lt_of_not_ge h'

-- The conjunction of a path, to hand one path to `Formula.closed`.
private def conj (path : List Row) : Formula :=
  path.foldr (fun r a => .both (.test r) a) (.lit true)

private theorem conjBranches (p : List Row) : (conj p).branches true = [p] := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    change List.flatMap (fun x => ((conj p).branches true).map (x ++ ·)) [[r]] = _
    rw [ih]; rfl

private theorem closedPath (p : List Row) (ns : List Nat) (h : Formula.check [p] [ns] = true)
    (v : Assignment) : (conj p).eval v = false := by
  apply Formula.closed (conj p) [ns]
  rw [conjBranches]; exact h

private theorem memLeft {α : Type} {x : α} {a : List α} (b : List α) (h : x ∈ a) :
    x ∈ a ++ b := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem memRight {α : Type} {x : α} (a : List α) {b : List α} (h : x ∈ b) :
    x ∈ a ++ b := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

private theorem sound (v : Assignment) (s : Split) : ∀ path f ps, paths path f s = some ps →
    (∀ rs ∈ ps, ∃ ns, Formula.check [rs] [ns] = true) →
    (conj path).eval v = true → f.eval v = false := by
  induction s with
  | leaf =>
    intro path f ps h each hp
    change (match lit? f with
      | some b => if b then some [path] else some []
      | none => some [path]) = some ps at h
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
  | node yes no iy iN =>
    intro path f ps h each hp
    change (match first f with
      | none => none
      | some r => match paths (r :: path) (subst r true f) yes with
        | none => none
        | some a => match paths (r.flip :: path) (subst r false f) no with
          | none => none
          | some b => some (a ++ b)) = some ps at h
    cases hf : first f with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h; dsimp only at h
      cases ha : paths (r :: path) (subst r true f) yes with
      | none => rw [ha] at h; cases h
      | some a =>
        cases hb : paths (r.flip :: path) (subst r false f) no with
        | none => rw [ha] at h; dsimp only at h; rw [hb] at h; cases h
        | some b =>
          rw [ha] at h; dsimp only at h; rw [hb] at h; cases h
          cases hr : (Formula.test r).eval v with
          | true =>
            rw [← evalSubst v r true hr f]
            refine iy _ _ a ha (fun rs m => each rs (memLeft _ m)) ?_
            change ((Formula.test r).eval v && (conj path).eval v) = true
            rw [hr, hp]; rfl
          | false =>
            rw [← evalSubst v r false hr f]
            refine iN _ _ b hb (fun rs m => each rs (memRight _ m)) ?_
            change ((Formula.test r.flip).eval v && (conj path).eval v) = true
            rw [flipEval r v hr, hp]; rfl

/-- If each path left by a split is closed by some weights, the formula is empty. -/
theorem empty (f : Formula) (s : Split) (ps : Formula.Branches) (h : paths [] f s = some ps)
    (each : ∀ rs ∈ ps, ∃ ns, Formula.check [rs] [ns] = true) : f.Empty :=
  fun v => sound v s [] f ps h each rfl

private theorem checkEach (ps : Formula.Branches) : ∀ ws, Formula.check ps ws = true →
    ∀ rs ∈ ps, ∃ ns, Formula.check [rs] [ns] = true := by
  induction ps with
  | nil => intro _ _ rs m; cases m
  | cons p ps ih =>
    intro ws h rs m
    cases ws with
    | nil => contradiction
    | cons ns ws =>
      unfold Formula.check at h
      dsimp only at h
      split at h
      · rename_i hit
        cases m with
        | head =>
          refine ⟨ns, ?_⟩
          unfold Formula.check
          dsimp only
          rw [ite_eq_left hit]
          unfold Formula.check
          rfl
        | tail _ m => exact ih ws h rs m
      · contradiction

/-- The same with one list of weights per path, in the order of `paths`, as
`Formula.closed` takes them. -/
theorem closed (f : Formula) (s : Split) (ps : Formula.Branches) (ws : Formula.Weights)
    (h : paths [] f s = some ps) (ok : Formula.check ps ws = true) : f.Empty :=
  empty f s ps h (checkEach ps ws ok)

end Split
end Pendula.Proof
