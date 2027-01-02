import Pendula.PilotCauses
import Pendula.Proof.ComparisonCore

/-!
What the findings of `diff` and `mutations` say, stated: first for one comparison,
which `ComparisonCauseEvidence.lean` proves for any check, so for both checkers.

A finding of a comparison that shows inputs is what the evaluator gives on them.

## What these statements do not say

* anything about a finding without inputs, whatever it claims;
* that the inputs of a finding meet the preconditions, where the statement does not
  say it;
* anything about the `operation` of a finding, or the side that it is labelled with.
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

/-- One comparison: a finding that shows inputs says something true of them, and a refuted
comparison has such a finding. -/
def ComparedEvidenceCauses : Prop :=
  ∀ (check : Nat → Formula → Evidence → Control Unit) (id : String) (a b : Obligation)
    (before after : UnitK) (q : Formula) (found : Evidence × Option String)
    (r : Goal × Option Finding × Verdict),
    Returns ((comparison_private% evidence) check id a b before after q found) r →
    (∀ f, r.2.1 = some f → f.witness = none ∨ Shown id before a.decl after b.decl f) ∧
      (r.2.2 = .refuted → ∃ f, r.2.1 = some f ∧ Shown id before a.decl after b.decl f)

end Pendula.Proof.Comparison
