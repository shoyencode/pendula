import Pendula.PilotReport

/-!
What a `REFUTED` answer of `verify` says about the cause, stated.

A report gives, for each refutation, a finding. The definitions below say what is
true of that finding. Two kinds of cause:

* a fault, an undefined postcondition or two results (`ExecutionCause`,
  `PostCause`, `AmbiguousCause`): the evaluator, run again on the shown inputs,
  gives a fault of that kind at that place, or accepts both results. This asks
  nothing of the certificate, of the checker or of the model;
* a claim that there is no input or no result (`DomainCause`,
  `ContradictionCause`): it rests on the certificate.

## What these statements do not say

* anything about the `operation`, the detail or the observed result that a
  finding also carries;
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

/-- The evaluator reads the preconditions first. So the shown inputs of a fault meet them, or
the fault is the one that reading the preconditions alone stops with. `name` must find `d` in
the program. -/
def ExecutionPreconditions : Prop :=
  ∀ (unit : UnitK) (name : String) (d : Decl Ty) (r : Record) (f : Finding),
    unit.program.find? (fun x => !x.constant && x.name.text == name) = some d →
    ExecutionCause unit name d r f →
    ∃ w observed, f.witness = some w ∧ unit.run name w.args = .error observed ∧
      (unit.checkCandidate d w.args none = .ok () ∨
        unit.checkCandidate d w.args none = .error observed)

/-- The same for an undefined postcondition. -/
def PostPreconditions : Prop :=
  ∀ (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding),
    PostCause unit d r f →
    ∃ w y observed, f.witness = some w ∧ unit.checkCandidate d w.args (some y) = .error observed ∧
      (unit.checkCandidate d w.args none = .ok () ∨
        unit.checkCandidate d w.args none = .error observed)

/-- One function: the report is that of its declaration, every diagnostic is an open goal or
has its cause, and a refuted function has at least one cause. -/
def FunctionCauses : Prop :=
  ∀ (check : Obligation → Record → Control Bool) (unit : UnitK) (o : Obligation) (r : Record)
    (facts : FunctionReport),
    Returns (confirmWith check unit o r) facts →
    facts.decl = o.decl ∧
    (∀ f ∈ facts.diagnostics, f.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r f) ∧
    (facts.verdict = .refuted → ∃ f ∈ facts.diagnostics, Cause unit r.name o.decl r f)

/-- The cause belongs to a function of the snapshot and to its record of the certificate. -/
def CausedBy (f : Snapshot.Frozen) (cert : Certificate) (tasks : List Obligation)
    (x : Finding) : Prop :=
  ∃ o ∈ tasks, ∃ r ∈ cert.records,
    r.name = o.decl.name.text ∧ Cause f.unit o.decl.name.text o.decl r x

/-- Every diagnostic of the report is an open goal, says why a function was left unchecked (which
has no goal and claims nothing), or has its cause; and a refuted report has a cause. -/
def Explained (f : Snapshot.Frozen) (cert : Certificate) (tasks : List Obligation)
    (report : Report) : Prop :=
  (∀ fn ∈ report.functions, ∀ x ∈ fn.diagnostics,
    x.issue.tag = "OPEN" ∨ (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
      CausedBy f cert tasks x) ∧
  (report.verdict = .refuted → ∃ x ∈ report.findings, CausedBy f cert tasks x)

/-- The report of the replay of a certificate, which both checkers run. -/
def ReportCauses : Prop :=
  ∀ (prepare : IO (Obligation → Record → Control Bool)) (f : Snapshot.Frozen)
    (cert : Certificate) (report : Report),
    Returns (replayWith prepare f cert) report →
    ∃ tasks, obligations f = .ok tasks ∧ Explained f cert tasks report

/-- What `verify` returns: the certificate `c` is one whose replay gave this very report. -/
def VerifyCauses : Prop :=
  ∀ (prepare : IO (Obligation → Record → Control Bool)) (pkg cert root : System.FilePath)
    (report : Report),
    Returns (verifyWith prepare pkg cert root) report →
    ∃ c tasks, Returns (replayWith prepare report.current c) report ∧
      obligations report.current = .ok tasks ∧ Explained report.current c tasks report

/-- K/2 only, one check: what a record claims to be empty is empty in the model. -/
def PilotEmptyCauses : Prop :=
  ∀ (o : Obligation) (r : Record) (strict : Bool),
    (∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) →
    ∀ f : Finding,
      (DomainCause r f → o.model.domain.Empty) ∧
      (ContradictionCause o.decl r f → ∃ q, o.alternative r.violation = some q ∧ q.Empty)

/-- K/2 only, the report of `verify`: when a finding claims that there is no input, or no allowed
result for the shown input, that is true of the model of its function. -/
def PilotVerifyEmpty : Prop :=
  ∀ (pkg cert root : System.FilePath) (report : Report),
    Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report →
    ∃ tasks, obligations report.current = .ok tasks ∧ ∀ fn ∈ report.functions,
      (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
      ∃ o ∈ tasks, o.decl = fn.decl ∧ ∀ x ∈ fn.diagnostics,
        (x.obligation = some "domain" → x.issue.tag = "EMPTY_DOMAIN" → o.model.domain.Empty) ∧
        (x.obligation = some "alternative" → x.issue.tag ≠ "OPEN" →
          ∃ v w q, x.witness = some w ∧ Shows o.decl v w ∧
            o.alternative (.witness v) = some q ∧ q.Empty)

end Pendula.Proof.Pilot
