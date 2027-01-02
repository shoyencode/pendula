import Pendula.Eval
import Pendula.Proof.Semantics

/-!
The translation of a program, stated and not proven. `obligations` turns each
function into a `Model`, and the checkers prove things about that model. Nothing
proves that the model says what the program does.

`Translation` is that link: when the model of a function is `Strict`, the function
is strict as the evaluator of `Eval.lean` runs it. The evaluator gives the program
its meaning here. The parser, the reader and the compiler stay outside: there is no
specification of the source text to compare them with.

It cannot be proven while `evaluate`, `arguments`, `clauses` and `implementation`
of `Semantics.lean` are `partial def`, which Lean sees as opaque (issue #170).
`TranslationLemmas.lean` proves parts that do not depend on them.
-/

set_option autoImplicit false

open Lean Elab Term Meta in
local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

def runtime (unit : UnitK) : Runtime := ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩

def bound (d : Decl Ty) (args : List Value) : Values := (d.params.map (·.1.text)).zip args

/-- One argument for each parameter, of its type. -/
def WellTyped (d : Decl Ty) (args : List Value) : Prop :=
  args.length = d.params.length ∧
    ∀ p ∈ d.params.zip args, (evaluator_private% valueMatches) p.1.2 p.2 = true

/-- Reading the preconditions of `d` on `args`, with `fuel`. -/
def readPre (unit : UnitK) (d : Decl Ty) (args : List Value) (fuel : Nat) :
    Except Issue (Unit × Nat) :=
  (checkClauses (runtime unit) fuel d.name d (bound d args) true).run fuel

/-- Reading the postconditions of `d` on `args` and a result, with `fuel`. -/
def readPost (unit : UnitK) (d : Decl Ty) (args : List Value) (result : Value) (fuel : Nat) :
    Except Issue (Unit × Nat) :=
  (checkClauses (runtime unit) fuel d.name d (("result", result) :: bound d args) false).run fuel

/-- `args` are well typed and meet the preconditions. -/
def Admitted (unit : UnitK) (d : Decl Ty) (args : List Value) : Prop :=
  WellTyped d args ∧ ∃ fuel left, readPre unit d args fuel = .ok ((), left)

/-- `result` is of the return type of `d` and meets its postconditions on `args`. -/
def Allowed (unit : UnitK) (d : Decl Ty) (args : List Value) (result : Value) : Prop :=
  (evaluator_private% valueMatches) d.output result = true ∧
    ∃ fuel left, readPost unit d args result fuel = .ok ((), left)

/-- What `Strict` is meant to say, of the program itself. Running out of fuel is the only way
to learn nothing. -/
structure SourceStrict (unit : UnitK) (d : Decl Ty) : Prop where
  /-- Some input meets the preconditions. -/
  inhabited : ∃ args, Admitted unit d args
  /-- Reading the preconditions never faults: they hold, or one of them does not. -/
  decided : ∀ args fuel e, WellTyped d args → readPre unit d args fuel = .error e →
    e.tag = "PRECONDITION" ∨ e.tag = "EVAL_LIMIT"
  /-- On an admitted input, the function returns a value of its type, which meets its
  postconditions, as `invoke` checks them. -/
  correct : ∀ args fuel, Admitted unit d args →
    match (invoke (runtime unit) fuel d.name d args).run fuel with
    | .ok (result, _) => (evaluator_private% valueMatches) d.output result = true
    | .error e => e.tag = "EVAL_LIMIT"
  /-- The postconditions can be read on every result of the return type. -/
  defined : ∀ args result fuel e, Admitted unit d args →
    (evaluator_private% valueMatches) d.output result = true →
    readPost unit d args result fuel = .error e →
    e.tag = "POSTCONDITION" ∨ e.tag = "EVAL_LIMIT"
  /-- At most one result meets the postconditions. -/
  unique : ∀ args a b, Admitted unit d args → Allowed unit d args a → Allowed unit d args b →
    (a == b) = true

/-- The translation is right: a strict model means a strict function. -/
def Translation : Prop :=
  ∀ (f : Snapshot.Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    ∀ o ∈ tasks, o.model.Strict → SourceStrict f.unit o.decl

end Pendula.Proof
