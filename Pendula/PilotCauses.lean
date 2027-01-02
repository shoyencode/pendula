import Pendula.PilotReport

/-!
What a `REFUTED` answer of `verify` says about the cause, stated.
`PilotCauseTheorems.lean` proves it.

A report gives, for each refutation, a finding. The statements below say what is
true of that finding. They hold for a run of `replayWith` with any check, so for
both checkers, as both build their findings with the same code.

Two kinds of cause:

* a finding that shows inputs (`ExecutionCause`, `PostCause`, `AmbiguousCause`):
  the evaluator, run again on these inputs, gives what the finding says. This
  asks nothing of the certificate, of the checker or of the model;
* a finding that says that a set of inputs or of results is empty (`DomainCause`,
  `ContradictionCause`): it rests on a claim of the certificate. For K/2,
  `PilotEmptyCauses` says that the claim is true of the model.

## What these statements do not say

* that the inputs of an `ExecutionCause` or of a `PostCause` meet the
  preconditions. It follows from the model (`PilotFacts`) and from the
  translation of the program into that model, which has no proof;
* anything about `diff` and `mutations`, whose own findings are built elsewhere;
* that the evaluator is right: it is what gives the program its meaning here.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- The fault that the evaluator stops with is the one that `cause` names: same kind, same
place, and, but for an overflow, same function and same clause. -/
def SameFault (observed cause : Issue) : Prop :=
  observed.tag = cause.tag ∧ observed.location = cause.location ∧
    (cause.tag = "OVERFLOW" ∨ (observed.owner = cause.owner ∧ observed.clause = cause.clause))

/-- The inputs that the finding shows are those of the assignment `v`. -/
def Shows (d : Decl Ty) (v : Assignment) (w : Witness) : Prop :=
  ∃ u, inputs d v = .ok u ∧ u.inputs = w.inputs

/-- "This input makes the function fault": running it does. A result that the finding shows
as allowed for the same input is one that the contract accepts. -/
def ExecutionCause (unit : UnitK) (name : String) (d : Decl Ty) (r : Record) (f : Finding) :
    Prop :=
  f.obligation = some "execution" ∧ ∃ v w cause observed,
    r.violation = .witness v ∧ f.witness = some w ∧ Shows d v w ∧
    unit.run name w.args = .error observed ∧ SameFault observed cause ∧
    (f.issue = cause ∨ f.issue = {cause with tag := "UNDEFINED_PRE"}) ∧
    ∀ y ∈ w.allowed, unit.checkCandidate d w.args (some y) = .ok ()

/-- "This result makes a postcondition fault": checking it does. -/
def PostCause (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding) : Prop :=
  f.obligation = some "defined" ∧ ∃ v w y cause observed,
    r.undefinedPost = .witness v ∧ f.witness = some w ∧ Shows d v w ∧ w.candidate = some y ∧
    unit.checkCandidate d w.args (some y) = .error observed ∧ SameFault observed cause ∧
    f.issue = {cause with tag := "UNDEFINED_POST"}

/-- "This input has two allowed results": both meet the contract, and they differ. -/
def AmbiguousCause (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding) : Prop :=
  f.obligation = some "unique" ∧ f.issue.tag = "NON_UNIQUE" ∧ ∃ v w a b,
    r.ambiguous = .witness v ∧ f.witness = some w ∧ Shows d v w ∧ w.allowed = [a, b] ∧
    unit.checkCandidate d w.args (some a) = .ok () ∧
    unit.checkCandidate d w.args (some b) = .ok () ∧ (a == b) = false

/-- "No input meets the preconditions": the record claims it. -/
def DomainCause (r : Record) (f : Finding) : Prop :=
  f.obligation = some "domain" ∧ f.issue.tag = "EMPTY_DOMAIN" ∧ f.witness = none ∧
    r.domain.isClosed = true

/-- "This input has no allowed result": the record claims it. -/
def ContradictionCause (d : Decl Ty) (r : Record) (f : Finding) : Prop :=
  f.obligation = some "alternative" ∧ ∃ v w e,
    r.violation = .witness v ∧ r.alternative = some e ∧ e.isClosed = true ∧
    f.witness = some w ∧ Shows d v w ∧
    ((f.issue.tag = "CONTRADICTORY_POST" ∧ r.undefinedPost.isClosed = true) ∨
      f.issue.tag = "NO_RESULT")

def Cause (unit : UnitK) (name : String) (d : Decl Ty) (r : Record) (f : Finding) : Prop :=
  ExecutionCause unit name d r f ∨ PostCause unit d r f ∨ AmbiguousCause unit d r f ∨
    DomainCause r f ∨ ContradictionCause d r f

/-- One function: every diagnostic is an open goal or has its cause, and a refuted function
has at least one cause. -/
def FunctionCauses : Prop :=
  ∀ (check : Obligation → Record → Control Bool) (unit : UnitK) (o : Obligation) (r : Record)
    (facts : FunctionReport),
    Returns (confirmWith check unit o r) facts →
    (∀ f ∈ facts.diagnostics, f.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r f) ∧
    (facts.verdict = .refuted → ∃ f ∈ facts.diagnostics, Cause unit r.name o.decl r f)

/-- The cause belongs to a function of the snapshot and to its record of the certificate. -/
def CausedBy (f : Snapshot.Frozen) (cert : Certificate) (tasks : List Obligation)
    (x : Finding) : Prop :=
  ∃ o ∈ tasks, ∃ r ∈ cert.records,
    r.name = o.decl.name.text ∧ Cause f.unit o.decl.name.text o.decl r x

/-- The promise made to the user about a `REFUTED` report of `verify`. A function left
unchecked, which has no goal, says why in its diagnostic and claims nothing. -/
def ReportCauses : Prop :=
  ∀ (prepare : IO (Obligation → Record → Control Bool)) (f : Snapshot.Frozen)
    (cert : Certificate) (report : Report),
    Returns (replayWith prepare f cert) report →
    ∃ tasks, obligations f = .ok tasks ∧
      (∀ fn ∈ report.functions, ∀ x ∈ fn.diagnostics,
        x.issue.tag = "OPEN" ∨ (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
          CausedBy f cert tasks x) ∧
      (report.verdict = .refuted → ∃ x ∈ report.findings, CausedBy f cert tasks x)

/-- The same promise about what `verify` returns, for the snapshot that it reports. -/
def VerifyCauses : Prop :=
  ∀ (prepare : IO (Obligation → Record → Control Bool)) (pkg cert root : System.FilePath)
    (report : Report),
    Returns (verifyWith prepare pkg cert root) report → report.verdict = .refuted →
    ∃ c tasks, obligations report.current = .ok tasks ∧
      ∃ x ∈ report.findings, CausedBy report.current c tasks x

/-- K/2 only: what a record claims to be empty is empty in the model. -/
def PilotEmptyCauses : Prop :=
  ∀ (o : Obligation) (r : Record) (strict : Bool),
    (∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) →
    ∀ f : Finding,
      (DomainCause r f → o.model.domain.Empty) ∧
      (ContradictionCause o.decl r f → ∃ q, o.alternative r.violation = some q ∧ q.Empty)

end Pendula.Proof.Pilot
