import Pendula.PilotCauses
import Pendula.Proof.ComparisonCore

/-!
What the findings of `diff` and `mutations` say, stated. `ComparisonCauseTheorems.lean`
proves it, for any check, so for both checkers.

A finding of a comparison that shows inputs is what the evaluator gives on them. A
function that is not total on both sides is reported with `NOT_TOTAL` and the
findings of `verify` for each side, which `PilotCauses.lean` describes.

## What these statements do not say

* that a refuted prerequisite has a cause among the findings that are reported with
  `NOT_TOTAL`;
* that the inputs of a finding meet the preconditions, where the statement does not
  say it;
* anything about a changed signature, a removed function, or the whole report.
-/

set_option autoImplicit false

open Lean Elab Term Meta in
local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

namespace Pendula.Proof.Comparison

open Pendula.Front Pendula.Proof Pendula.Proof.Pilot

/-- `args` meet the preconditions of `a` in `u`, and one of `b` in `u'` refuses them. -/
def Narrows (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty) (args : List String) : Prop :=
  u.checkCandidate a args none = .ok () ∧
    ∃ e, u'.checkCandidate b args none = .error e ∧ e.tag = "PRECONDITION"

/-- `b` in `u'` allows on the shown inputs a result that a postcondition of `a` in `u`
refuses. -/
def Weakens (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty) (w : Witness) : Prop :=
  ∃ y, w.candidate = some y ∧ u'.checkPost b w.args y = .ok () ∧
    ∃ e, u.checkCandidate a w.args (some y) = .error e ∧ e.tag = "POSTCONDITION"

/-- What the finding of the comparison `id` of `a` in `u` with `b` in `u'` says. -/
def Shown (id : String) (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty)
    (f : Finding) : Prop :=
  f.obligation = some id ∧ f.issue.tag = id ∧ ∃ w, f.witness = some w ∧
    if id = "BEHAVIOR" then
      ∃ x y, u.run a.name.text w.args = .ok x ∧ u'.run b.name.text w.args = .ok y ∧
        (x == y) = false ∧ w.before = some x ∧ w.after = some y
    else if id = "COMP-1" ∨ id = "REVERSE-1" then Narrows u a u' b w.args
    else Weakens u a u' b w

/-- A finding of the comparison of the baseline `a` with the proposal `b`. The `REVERSE`
comparisons of `mutations` go from the proposal to the baseline. -/
def Compared (old new : UnitK) (a b : Decl Ty) (f : Finding) : Prop :=
  (∃ id ∈ ["COMP-1", "COMP-2", "BEHAVIOR"], Shown id old a new b f) ∨
    (∃ id ∈ ["REVERSE-1", "REVERSE-2"], Shown id new b old a f)

/-- A cause that `verify` would give for one of the two sides. -/
def SideCause (old new : UnitK) (a b : Obligation) (f : Finding) : Prop :=
  (∃ room, Cause old (Search.recordWithReasons a room).1.name a.decl
    (Search.recordWithReasons a room).1 f) ∨
  (∃ room, Cause new (Search.recordWithReasons b room).1.name b.decl
    (Search.recordWithReasons b room).1 f)

/-- The comparison of one function. -/
def ComparedFunctionCauses : Prop :=
  ∀ (checkRecord : Obligation → Record → Control Bool)
    (checkEvidence : Nat → Formula → Evidence → Control Unit) (a b : Obligation)
    (old new : UnitK) (mutation : Bool) (start : Search.Room) (facts : FunctionReport),
    Returns ((comparison_private% compareFunction) checkRecord checkEvidence a b old new
      mutation start) facts →
    (∀ f ∈ facts.diagnostics, f.witness = none ∨ f.issue.tag = "OPEN" ∨
      Compared old new a.decl b.decl f ∨ SideCause old new a b f) ∧
    (facts.verdict = .refuted →
      (∃ f ∈ facts.diagnostics, Compared old new a.decl b.decl f) ∨
        ∃ f ∈ facts.diagnostics, f.issue.tag = "NOT_TOTAL")

end Pendula.Proof.Comparison
