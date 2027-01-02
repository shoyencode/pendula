import Pendula.Eval
import Pendula.Proof.ReplayCore

/-!
The translation of a program, stated and not proven. `obligations` turns each
function into a `Model`, and the checkers prove things about that model. Nothing
proves that the model says what the program does.

`Faithful` is that link, input by input: on each assignment, the three flows of a
model do what the evaluator of `Eval.lean` does on the inputs that the assignment
stands for, every well-typed input and result has its assignment, and a model that
accepts some assignment accepts one that stands for inputs. The
evaluator gives the program its meaning here. `Translation` is what it is meant
to give for a `PROVED` answer of `verify`: a strict model means a strict
function, and `TranslationReduction.lean` proves that `Faithful` gives it. What
`Faithful` gives for claims of emptiness and for `diff` is not proven. The parser, the reader and the
compiler stay outside: there is no specification of the source text to compare
them with.

`Faithful` is not proven (issue #170). The functions that they speak about are all
total, so that a proof can be written. `TranslationLemmas.lean` proves first parts of it.
-/

set_option autoImplicit false

open Lean Elab Term Meta in
local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

open Lean Elab Term Meta in
local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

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

/-- What `Strict` is meant to say, of the program itself. Each reading ends with some fuel, so
`EVAL_LIMIT` below only means that the fuel was too small. -/
structure SourceStrict (unit : UnitK) (d : Decl Ty) : Prop where
  /-- Some input meets the preconditions. -/
  inhabited : ∃ args, Admitted unit d args
  /-- Reading the preconditions ends: some fuel is enough. -/
  checked : ∀ args, WellTyped d args →
    ∃ fuel, ∀ e, readPre unit d args fuel = .error e → e.tag ≠ "EVAL_LIMIT"
  /-- On an admitted input, the function returns. -/
  returns : ∀ args, Admitted unit d args →
    ∃ fuel result left, (invoke (runtime unit) fuel d.name d args).run fuel = .ok (result, left)
  /-- Reading the postconditions on an admitted input ends. -/
  readable : ∀ args result, Admitted unit d args →
    (evaluator_private% valueMatches) d.output result = true →
    ∃ fuel, ∀ e, readPost unit d args result fuel = .error e → e.tag ≠ "EVAL_LIMIT"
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

/-- The entries that a symbolic table stands for: the first `length` of its two places. -/
def tableEntries (t : SymbolicTable) (v : Assignment) : List TableEntry :=
  ([t.first, t.second].take (t.length.eval v)).map fun e =>
    ⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩

mutual

/-- On `v`, the symbolic result `x` of type `ty` stands for `value`. -/
def Denotes (v : Assignment) (ty : Ty) : Sym → Value → Prop
  | .num n, .num k => k = n.value v
  | .flag f, .truth b => b = f.eval v
  | .record name xs, .record actual values =>
    name = actual ∧ match ty with
      | .record _ fields => DenotesFields v fields xs values
      | _ => False
  | .table name t, .table actual entries => name = actual ∧ entries = tableEntries t v
  | .success x, .success value =>
    match ty with
    | .outcome payload _ => Denotes v payload x value
    | _ => False
  | .failure i, .failure reason =>
    match ty with
    | .outcome _ reasons => reasons[i]? = some reason
    | _ => False
  | _, _ => False

def DenotesFields (v : Assignment) (fields : List (String × Ty)) :
    List (String × Sym) → Values → Prop
  | [], [] => fields = []
  | (k, x) :: xs, (label, value) :: values =>
    match fields with
    | (_, ty) :: rest => k = label ∧ Denotes v ty x value ∧ DenotesFields v rest xs values
    | [] => False
  | _, _ => False

end

/-- Reading the preconditions on `args` does what the exit of the model says. -/
def EntryAgrees (unit : UnitK) (d : Decl Ty) (args : List Value) : Exit → Prop
  | .returned _ => ∃ fuel left, readPre unit d args fuel = .ok ((), left)
  | .outside => ∃ fuel e, readPre unit d args fuel = .error e ∧ e.tag = "PRECONDITION"
  | .fault _ => ∃ fuel e, readPre unit d args fuel = .error e ∧
      e.tag ≠ "PRECONDITION" ∧ e.tag ≠ "EVAL_LIMIT"

/-- Running the function on `args` returns what the model returns, a value of the return type, or
stops where it stops. -/
def BodyAgrees (unit : UnitK) (d : Decl Ty) (args : List Value) (v : Assignment) : Exit → Prop
  | .returned x => ∃ fuel result left,
      (invoke (runtime unit) fuel d.name d args).run fuel = .ok (result, left) ∧
        Denotes v d.output x result ∧ (evaluator_private% valueMatches) d.output result = true
  | _ => ∃ fuel e, (invoke (runtime unit) fuel d.name d args).run fuel = .error e ∧
      e.tag ≠ "EVAL_LIMIT"

/-- Reading the postconditions on `args` and `result` does what the exit of the model says. A value
that the model returns stands for `result`. -/
def PostAgrees (unit : UnitK) (d : Decl Ty) (args : List Value) (v : Assignment) (result : Value) :
    Exit → Prop
  | .returned x => (∃ fuel left, readPost unit d args result fuel = .ok ((), left)) ∧
      Denotes v d.output x result
  | .outside => ∃ fuel e, readPost unit d args result fuel = .error e ∧ e.tag = "POSTCONDITION"
  | .fault _ => ∃ fuel e, readPost unit d args result fuel = .error e ∧
      e.tag ≠ "POSTCONDITION" ∧ e.tag ≠ "EVAL_LIMIT"

/-- The payload slots of a candidate are in range also when its tag is an error: the model reads
their bounds first. Those of a table are only read on success. -/
def PayloadInRange (d : Decl Ty) (v : Assignment) (right := false) : Prop :=
  match d.output with
  | .outcome (.table ..) _ => True
  | .outcome ty _ =>
    ∃ x, (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v) ty).run'
      (d.inputSlots + if right then d.resultSlots else 0) = .ok x
  | _ => True

/-- The model of `o` does on `v` what the evaluator does on `args`. `left` and `right` read the
same postconditions, each on its own candidate result. -/
structure Agrees (unit : UnitK) (o : Obligation) (v : Assignment) (args : List Value) : Prop where
  typed : WellTyped o.decl args
  entry : EntryAgrees unit o.decl args (o.model.entry.run v)
  body : (o.model.entry.run v).accepted = true →
    BodyAgrees unit o.decl args v (o.model.checkedBody.run v)
  left : (o.model.entry.run v).accepted = true → ∀ result, candidate o.decl v = .ok result →
    PayloadInRange o.decl v → PostAgrees unit o.decl args v result (o.model.left.run v)
  right : (o.model.entry.run v).accepted = true → ∀ result, candidate o.decl v true = .ok result →
    PayloadInRange o.decl v true → PostAgrees unit o.decl args v result (o.model.right.run v)

/-- The link between the program and its models, input by input. -/
def Faithful : Prop :=
  ∀ (f : Snapshot.Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    ∀ o ∈ tasks, o.notBuilt = false →
      (∀ v w, inputs o.decl v = .ok w → Agrees f.unit o v (w.inputs.map (·.2))) ∧
      (∀ args a b, WellTyped o.decl args →
        (evaluator_private% valueMatches) o.decl.output a = true →
        (evaluator_private% valueMatches) o.decl.output b = true →
        ∃ v w, inputs o.decl v = .ok w ∧ w.inputs.map (·.2) = args ∧
          candidate o.decl v = .ok a ∧ candidate o.decl v true = .ok b ∧
          PayloadInRange o.decl v ∧ PayloadInRange o.decl v true) ∧
      (∀ v, (o.model.entry.run v).accepted = true →
        ∃ v' w, inputs o.decl v' = .ok w ∧ (o.model.entry.run v').accepted = true)

/-- The translation is right for `verify`: a strict model means a strict function. -/
def Translation : Prop :=
  ∀ (f : Snapshot.Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    ∀ o ∈ tasks, o.model.Strict → SourceStrict f.unit o.decl

end Pendula.Proof
