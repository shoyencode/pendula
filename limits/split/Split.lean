import Pendula.Proof.Leaves

-- Study of issue 60, not part of Pendula: the form of a split certificate, and the one theorem that
-- the kernel is given. The certificate names no inequality; each path that is left has its weights.
set_option autoImplicit false

namespace Pendula.Proof

deriving instance Lean.ToExpr for Shape

namespace Shape

-- The shape is written in preorder, "1" for a split and "0" for a leaf.
def decodeFrom : Nat → List Char → Option (Shape × List Char)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, c :: rest =>
    if c == '0' then some (.leaf, rest)
    else if c == '1' then do
      let (yes, rest) ← decodeFrom fuel rest
      let (no, rest) ← decodeFrom fuel rest
      return (.split yes no, rest)
    else none

def decode (maxNodes : Nat) (text : String) : Option Shape := do
  if text.length > maxNodes then none
  else match decodeFrom (text.length + 1) text.toList with
    | some (s, []) => some s
    | _ => none

def accepts (f : Formula) (s : Shape) (ws : Formula.Weights) : Bool :=
  match leaves [] f s with
  | some paths => Formula.check paths ws
  | none => false

theorem checkEach (paths : Formula.Branches) : ∀ ws, Formula.check paths ws = true →
    ∀ rs ∈ paths, ∃ ns, Formula.check [rs] [ns] = true := by
  induction paths with
  | nil => intro _ _ rs m; cases m
  | cons p paths ih =>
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

theorem closedSplit (f : Formula) (s : Shape) (ws : Formula.Weights) (ok : accepts f s ws = true) :
    f.Empty := by
  unfold accepts at ok
  cases h : leaves [] f s with
  | none => rw [h] at ok; contradiction
  | some paths =>
    rw [h] at ok
    exact empty f s paths h (checkEach paths ws ok)

end Shape
end Pendula.Proof

#print axioms Pendula.Proof.Shape.closedSplit
