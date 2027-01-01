import Pendula.Proof.Split

/-!
The split of `Pendula/Proof/Split.lean`: a formula is empty when weights close every path
that the split leaves. The split names no inequality, so it can only say where to go on.
-/

set_option autoImplicit false

open Pendula.Proof

private def x : Lin := .var 0
private def y : Lin := .var 1
private def upTo5 : Row := ⟨x, .const 5⟩
private def upTo7 : Row := ⟨x, .const 7⟩
private def from10 : Row := ⟨.const 10, x⟩
private def noY : Row := ⟨y, .const 0⟩

-- (x ≤ 5 or x ≤ 7) and 10 ≤ x and y ≤ 0: empty.
private def empty : Formula :=
  .both (.either (.test upTo5) (.test upTo7)) (.both (.test from10) (.test noY))

-- Splits on x ≤ 5, then on what is left. It stops as soon as a path is contradictory.
private def yes : Split := .node .leaf .leaf
private def no : Split := .node (.node .leaf .leaf) .leaf
private def short : Split := .node yes no
private def shortPaths : Formula.Branches := [[from10, upTo5], [from10, upTo7, upTo5.flip]]
private def shortWeights : Formula.Weights := [[1, 1], [1, 1, 0]]

-- Another valid split: it goes on to y ≤ 0 on a path that was already contradictory.
private def long : Split := .node (.node yes .leaf) no
private def longPaths : Formula.Branches := [[noY, from10, upTo5], [from10, upTo7, upTo5.flip]]
private def longWeights : Formula.Weights := [[0, 1, 1], [1, 1, 0]]

-- The theorem on both splits, with the kernel reducing `Split.paths` and `Formula.check`.
example : empty.Empty := Split.closed empty short shortPaths shortWeights rfl rfl
example : empty.Empty := Split.closed empty long longPaths longWeights rfl rfl

-- The form for a checker that takes one path at a time.
example : empty.Empty :=
  Split.empty empty short shortPaths rfl fun rs listed => by
    cases listed with
    | head => exact ⟨[1, 1], rfl⟩
    | tail _ listed =>
      cases listed with
      | head => exact ⟨[1, 1, 0], rfl⟩
      | tail _ listed => cases listed

-- A negation: not (x ≤ 10) and x ≤ 5.
private def upTo10 : Row := ⟨x, .const 10⟩
private def negated : Formula := .both (.neg (.test upTo10)) (.test upTo5)
example : negated.Empty :=
  Split.closed negated (.node .leaf (.node .leaf .leaf)) [[upTo5, upTo10.flip]] [[1, 1]] rfl rfl

-- No axiom. The guards of `scripts/check.sh` let the three standard ones through, and the
-- official checker would then refuse every certificate that holds a split.
/-- info: 'Pendula.Proof.Split.closed' does not depend on any axioms -/
#guard_msgs in #print axioms Split.closed
/-- info: 'Pendula.Proof.Split.empty' does not depend on any axioms -/
#guard_msgs in #print axioms Split.empty

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"TestSplit: {label}"

/-- Whether this split with these weights closes `f`. -/
private def accepts (f : Formula) (s : Split) (ws : Formula.Weights) : Bool :=
  match Split.paths [] f s with
  | some ps => Formula.check ps ws
  | none => false

private def listed (label : String) (f : Formula) (s : Split)
    (expected : Option Formula.Branches) : IO Unit :=
  require label (decide (Split.paths [] f s = expected))

def main : IO Unit := do
  listed "paths of the short split" empty short (some shortPaths)
  listed "paths of the long split" empty long (some longPaths)
  require "a true split is accepted" (accepts empty short shortWeights)
  require "a different valid split is accepted" (accepts empty long longWeights)
  require "wrong weights" (!accepts empty short [[1, 0], [1, 1, 0]])
  require "weights on the wrong row" (!accepts empty short [[1, 1], [0, 1, 1]])
  require "missing weights of a path" (!accepts empty short [[1, 1]])
  require "weights of a path that is not listed" (!accepts empty short (shortWeights ++ [[1]]))
  require "no weights" (!accepts empty short [])
  -- A node has two sides by construction. A side that does not split far enough leaves a
  -- path that no weights close, and one side alone does not stand for the whole split.
  listed "one side not split" empty (.node .leaf no)
    (some [[upTo5], [from10, upTo7, upTo5.flip]])
  require "one side not split" (!accepts empty (.node .leaf no) [[1], [1, 1, 0]])
  require "one side alone" (!accepts empty yes [[1, 1]])
  require "no split at all" (!accepts empty .leaf [[]])
  -- A split where no inequality is left is not a shorter list of paths: it is refused.
  listed "split of a literal" (.lit false) yes none
  listed "split below the last inequality" empty
    (.node (.node (.node .leaf .leaf) yes) no) none
  require "split below the last inequality"
    (!accepts empty (.node (.node (.node .leaf .leaf) yes) no) shortWeights)
  -- A formula that some value satisfies keeps a path that nothing closes.
  listed "satisfiable formula" (.test upTo5) yes (some [[upTo5]])
  require "satisfiable formula" (!accepts (.test upTo5) yes [[1]])
  IO.println "TestSplit: ok"
