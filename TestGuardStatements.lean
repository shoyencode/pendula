import Pendula.PilotReport
import Pendula.PilotComparisonVerdict
import Pendula.PilotCausePreconditions
import Pendula.PilotCauseTheorems
import Pendula.PilotCauseReport
import Pendula.PilotCauseEmpty
import Pendula.ComparisonCauseEvidence
import Pendula.ComparisonCauseTheorems
import Pendula.TranslationStatement
import Pendula.TranslationDecls
import VerifyPendula

/-!
What K/2's theorems say, written out. The axiom guards check what a theorem rests
on, not what it says: with `PilotFacts` or `Model.Unique` replaced by `True`, every
proof still passes. Each equation below is checked by `rfl`, so a definition that
is weakened no longer matches, and a change of meaning has to be written here too.

This file trusts the syntax of the modules it imports: `TestGuardCode.lean` runs
first and checks it.

It does not write out what the statements speak about: the evaluator, the reader,
`obligations`, `replayWith`, `verifyWith` and `analyzeWith`.
-/

set_option autoImplicit false

open Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Comparison
  Pendula.Proof.Pilot Pendula.PilotCommand
open System Lean Elab Term

local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

/-! ### The official meaning of a formula and of an obligation -/

example : Formula.Empty = fun (f : Formula) => ∀ v, f.eval v = false := rfl

example : Model.domain = fun (m : Model) => m.entry.query fun e => .lit e.accepted := rfl

example : Model.violation = fun (m : Model) =>
    .either (m.entry.query fun e => .lit e.failed)
      (.both m.domain (m.checkedBody.query fun e => .lit (!e.accepted))) := rfl

example : Model.undefinedPost = fun (m : Model) =>
    .both m.domain (m.left.query fun e => .lit e.failed) := rfl

example : Model.ambiguous = fun (m : Model) =>
    .both m.domain (m.left.query fun a => m.right.query a.different) := rfl

example : Model.InhabitedDomain = fun (m : Model) => ∃ v, (m.entry.run v).accepted = true := rfl

example : Model.Correct = fun (m : Model) => ∀ v, (m.entry.run v).failed = false ∧
    ((m.entry.run v).accepted = true → ∃ out, m.checkedBody.run v = .returned out) := rfl

example : Model.Defined = fun (m : Model) =>
    ∀ v, (m.entry.run v).accepted = true → (m.left.run v).failed = false := rfl

example : Model.Unique = fun (m : Model) => ∀ v, (m.entry.run v).accepted = true →
    ((m.left.run v).different (m.right.run v)).eval v = false := rfl

example : Model.Strict = fun (m : Model) =>
    m.InhabitedDomain ∧ m.Correct ∧ m.Defined ∧ m.Unique := rfl

/-! ### K/2's theorems -/

example {α : Type} : @Pilot.Returns α = fun (action : Control α) (value : α) =>
    ∃ before after, action.run before = .ok (.ok value) after := rfl

example : Accepts = fun (o : Obligation) (r : Record) =>
    ∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) true := rfl

example : PilotSound = ∀ (o : Obligation) (r : Record), Accepts o r → o.model.Strict := rfl

example : Established = fun (q : Formula) (e : Evidence) =>
    match e with
    | .witness values => q.eval values = true
    | .closed _ => q.Empty
    | .unknown => True
    | .split _ _ => q.Empty := by
  funext q e
  cases e <;> rfl

-- Which evidence claims that a formula is empty: the statements below speak through it.
example : Evidence.isClosed = fun (e : Evidence) =>
    match e with
    | .closed _ => true
    | .split _ _ => true
    | .witness _ => false
    | .unknown => false := by
  funext e
  cases e <;> rfl

example : PilotFacts = ∀ (o : Obligation) (r : Record) (strict : Bool),
    (∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) →
    (∀ v, r.domain = .witness v → o.model.InhabitedDomain) ∧
    (r.domain.isClosed = true → o.model.domain.Empty) ∧
    (r.violation.isClosed = true → o.model.Correct) ∧
    (∀ v, r.violation = .witness v → o.model.violation.eval v = true) ∧
    (r.undefinedPost.isClosed = true → o.model.Defined) ∧
    (∀ v, r.undefinedPost = .witness v → o.model.undefinedPost.eval v = true) ∧
    (r.ambiguous.isClosed = true → o.model.Unique) ∧
    (∀ v, r.ambiguous = .witness v → o.model.ambiguous.eval v = true) ∧
    (∀ q e, o.alternative r.violation = some q → r.alternative = some e → Established q e) := rfl

example : PilotVerdict = ∀ (f : Frozen) (cert : Certificate) (report : Report) (before after),
    (replayWith (preparePilot pilotUnit) f cert).run before = .ok (.ok report) after →
    report.verdict = .proved →
    ∃ tasks, obligations f = .ok tasks ∧ ∀ o ∈ tasks, o.model.Strict := rfl

example : PilotSound := pilotSound
example : PilotFacts := pilotFacts
-- What the statements said before certificates could hold splits still follows.
example (facts : PilotFacts) (o : Obligation) (r : Record) (strict : Bool)
    (ran : ∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) :
    (∀ w, r.domain = .closed w → o.model.domain.Empty) ∧
    (∀ w, r.violation = .closed w → o.model.Correct) ∧
    (∀ w, r.undefinedPost = .closed w → o.model.Defined) ∧
    (∀ w, r.ambiguous = .closed w → o.model.Unique) := by
  obtain ⟨_, domain, violation, _, defined, _, unique, _⟩ := facts o r strict ran
  exact ⟨fun _ h => domain (h ▸ rfl), fun _ h => violation (h ▸ rfl),
    fun _ h => defined (h ▸ rfl), fun _ h => unique (h ▸ rfl)⟩
example : PilotVerdict := pilotVerdict

example : ∀ unit, Returns loadPilot unit → unit = pilotUnit := pilotLoaded

example : ∀ (pkg cert root : FilePath) (report : Report),
    Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report →
    report.verdict = .proved →
    ∃ tasks, obligations report.current = .ok tasks ∧ ∀ o ∈ tasks, o.model.Strict :=
  pilotVerified

example : ∀ (f : Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    tasks.map (·.decl.name.text) = (f.unit.program.filter (!·.constant)).map (·.name.text) :=
  inventory

/-! ### What a `REFUTED` answer of `verify` says about the cause -/

example : SameFault = fun (observed cause : Issue) =>
    observed.tag = cause.tag ∧ observed.location = cause.location ∧
      (cause.tag = "OVERFLOW" ∨ (observed.owner = cause.owner ∧ observed.clause = cause.clause)) :=
  rfl

example : Shows = fun (d : Decl Ty) (v : Assignment) (w : Witness) =>
    ∃ u, inputs d v = .ok u ∧ u.inputs = w.inputs := rfl

example : ExecutionCause = fun (unit : UnitK) (name : String) (d : Decl Ty) (r : Record)
    (f : Finding) =>
    f.obligation = some "execution" ∧ ∃ v w cause observed,
      r.violation = .witness v ∧ f.witness = some w ∧ Shows d v w ∧
      unit.run name w.args = .error observed ∧ SameFault observed cause ∧
      (f.issue = cause ∨ f.issue = {cause with tag := "UNDEFINED_PRE"}) ∧
      ∀ y ∈ w.allowed, unit.checkCandidate d w.args (some y) = .ok () := rfl

example : PostCause = fun (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding) =>
    f.obligation = some "defined" ∧ ∃ v w y cause observed,
      r.undefinedPost = .witness v ∧ f.witness = some w ∧ Shows d v w ∧ w.candidate = some y ∧
      unit.checkCandidate d w.args (some y) = .error observed ∧ SameFault observed cause ∧
      f.issue = {cause with tag := "UNDEFINED_POST"} := rfl

example : AmbiguousCause = fun (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding) =>
    f.obligation = some "unique" ∧ f.issue.tag = "NON_UNIQUE" ∧ ∃ v w a b,
      r.ambiguous = .witness v ∧ f.witness = some w ∧ Shows d v w ∧ w.allowed = [a, b] ∧
      unit.checkCandidate d w.args (some a) = .ok () ∧
      unit.checkCandidate d w.args (some b) = .ok () ∧ (a == b) = false := rfl

example : DomainCause = fun (r : Record) (f : Finding) =>
    f.obligation = some "domain" ∧ f.issue.tag = "EMPTY_DOMAIN" ∧ f.witness = none ∧
      r.domain.isClosed = true := rfl

example : ContradictionCause = fun (d : Decl Ty) (r : Record) (f : Finding) =>
    f.obligation = some "alternative" ∧ ∃ v w e,
      r.violation = .witness v ∧ r.alternative = some e ∧ e.isClosed = true ∧
      f.witness = some w ∧ Shows d v w ∧
      ((f.issue.tag = "CONTRADICTORY_POST" ∧ r.undefinedPost.isClosed = true) ∨
        f.issue.tag = "NO_RESULT") := rfl

example : Cause = fun (unit : UnitK) (name : String) (d : Decl Ty) (r : Record) (f : Finding) =>
    ExecutionCause unit name d r f ∨ PostCause unit d r f ∨ AmbiguousCause unit d r f ∨
      DomainCause r f ∨ ContradictionCause d r f := rfl

example : ExecutionPreconditions = ∀ (unit : UnitK) (name : String) (d : Decl Ty) (r : Record)
    (f : Finding), unit.program.find? (fun x => !x.constant && x.name.text == name) = some d →
    ExecutionCause unit name d r f →
    ∃ w observed, f.witness = some w ∧ unit.run name w.args = .error observed ∧
      (unit.checkCandidate d w.args none = .ok () ∨
        unit.checkCandidate d w.args none = .error observed) := rfl

example : PostPreconditions = ∀ (unit : UnitK) (d : Decl Ty) (r : Record) (f : Finding),
    PostCause unit d r f →
    ∃ w y observed, f.witness = some w ∧ unit.checkCandidate d w.args (some y) = .error observed ∧
      (unit.checkCandidate d w.args none = .ok () ∨
        unit.checkCandidate d w.args none = .error observed) := rfl

example : FunctionCauses = ∀ (check : Obligation → Record → Control Bool) (unit : UnitK)
    (o : Obligation) (r : Record) (facts : FunctionReport),
    Returns (confirmWith check unit o r) facts →
    facts.decl = o.decl ∧
    (∀ f ∈ facts.diagnostics, f.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r f) ∧
    (facts.verdict = .refuted → ∃ f ∈ facts.diagnostics, Cause unit r.name o.decl r f) := rfl

example : CausedBy = fun (f : Frozen) (cert : Certificate) (tasks : List Obligation)
    (x : Finding) =>
    ∃ o ∈ tasks, ∃ r ∈ cert.records,
      r.name = o.decl.name.text ∧ Cause f.unit o.decl.name.text o.decl r x := rfl

example : Explained = fun (f : Frozen) (cert : Certificate) (tasks : List Obligation)
    (report : Report) =>
    (∀ fn ∈ report.functions, ∀ x ∈ fn.diagnostics,
      x.issue.tag = "OPEN" ∨ (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
        CausedBy f cert tasks x) ∧
    (report.verdict = .refuted → ∃ x ∈ report.findings, CausedBy f cert tasks x) := rfl

example : ReportCauses = ∀ (prepare : IO (Obligation → Record → Control Bool)) (f : Frozen)
    (cert : Certificate) (report : Report),
    Returns (replayWith prepare f cert) report →
    ∃ tasks, obligations f = .ok tasks ∧ Explained f cert tasks report := rfl

example : VerifyCauses = ∀ (prepare : IO (Obligation → Record → Control Bool))
    (pkg cert root : FilePath) (report : Report),
    Returns (verifyWith prepare pkg cert root) report →
    ∃ c tasks, Returns (replayWith prepare report.current c) report ∧
      obligations report.current = .ok tasks ∧ Explained report.current c tasks report := rfl

example : PilotEmptyCauses = ∀ (o : Obligation) (r : Record) (strict : Bool),
    (∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) →
    ∀ f : Finding,
      (DomainCause r f → o.model.domain.Empty) ∧
      (ContradictionCause o.decl r f → ∃ q, o.alternative r.violation = some q ∧ q.Empty) := rfl

example : PilotVerifyEmpty = ∀ (pkg cert root : FilePath) (report : Report),
    Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report →
    ∃ tasks, obligations report.current = .ok tasks ∧ ∀ fn ∈ report.functions,
      (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
      ∃ o ∈ tasks, o.decl = fn.decl ∧ ∀ x ∈ fn.diagnostics,
        (x.obligation = some "domain" → x.issue.tag = "EMPTY_DOMAIN" → o.model.domain.Empty) ∧
        (x.obligation = some "alternative" → x.issue.tag ≠ "OPEN" →
          ∃ v w q, x.witness = some w ∧ Shows o.decl v w ∧
            o.alternative (.witness v) = some q ∧ q.Empty) := rfl

example : PilotEmptyCauses := pilotEmptyCauses
example : PilotVerifyEmpty := pilotVerifyEmpty
example : ReportCauses := reportCauses
example : VerifyCauses := verifyCauses
example : FunctionCauses := functionCauses
example : ExecutionPreconditions := executionPreconditions
example : PostPreconditions := postPreconditions

/-! ### `diff` and `mutations` -/

example : lostDomain = fun (a b : Model) =>
    .both a.domain (b.entry.query fun e => .lit (!e.accepted)) := rfl

example : lostGuarantee = fun (a b : Model) =>
    .both a.domain (.both ((comparison_private% permitted) b)
      (a.left.query fun e => .lit (!e.accepted))) := rfl

example : (comparison_private% differentBody) = fun (a b : Model) =>
    .both a.domain (.both b.domain
      ((comparison_private% differentPaths) a.checkedBody b.checkedBody)) := rfl

example : (comparison_private% sameSignature) = fun (a b : Decl Ty) =>
    let params := fun (d : Decl Ty) => d.params.map fun (t, ty) => (t.text, ty)
    params a == params b && a.output == b.output := rfl

example : Preserved = fun (mutation : Bool) (a b : Obligation) =>
    (∀ o, o = a ∨ o = b → o.model.InhabitedDomain ∧ o.model.Correct ∧ o.model.Defined) ∧
    (lostDomain a.model b.model).Empty ∧ (lostGuarantee a.model b.model).Empty ∧
    (mutation = true → (lostDomain b.model a.model).Empty ∧
      (lostGuarantee b.model a.model).Empty ∧
      ((comparison_private% differentBody) a.model b.model).Empty) := rfl

example : PilotComparisonVerdict =
    ∀ (old current : Frozen) (mutation : Bool) (report : Report),
    Returns (analyzeWith (pilotChecks pilotUnit) old current mutation) report →
    report.verdict = .proved →
    ∃ before after, obligations old = .ok before ∧ obligations current = .ok after ∧
      ∀ a ∈ before, ∃ b ∈ after, a.decl.name.text = b.decl.name.text ∧
        (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b := rfl

example : PilotComparisonVerdict := pilotComparisonVerdict

example : ∀ (baseline proposal : FilePath) (mutation : Bool) (report : Report),
    Returns (compareFilesWith (pilotChecks pilotUnit) baseline proposal mutation) report →
    report.verdict = .proved →
    ∃ old, Returns (liftM (reopen baseline)) old ∧ report.baseline = some old ∧
      ∃ before after, obligations old = .ok before ∧ obligations report.current = .ok after ∧
        ∀ a ∈ before, ∃ b ∈ after, a.decl.name.text = b.decl.name.text ∧
          (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b :=
  pilotCompared

/-! ### What the findings of one comparison say -/

example : Narrows = fun (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty)
    (args : List String) => (u.checkCandidate a args none = .ok () ∧
    ∃ e, u'.checkCandidate b args none = .error e ∧ e.tag = "PRECONDITION") := rfl

example : Weakens = fun (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty) (w : Witness) =>
    ∃ y, w.candidate = some y ∧ u'.checkPost b w.args y = .ok () ∧
      ∃ e, u.checkCandidate a w.args (some y) = .error e ∧ e.tag = "POSTCONDITION" := rfl

example : Shown = fun (id : String) (u : UnitK) (a : Decl Ty) (u' : UnitK) (b : Decl Ty)
    (f : Finding) => (f.obligation = some id ∧ f.issue.tag = id ∧ ∃ w, f.witness = some w ∧
    if id = "BEHAVIOR" then
      ∃ x y, u.run a.name.text w.args = .ok x ∧ u'.run b.name.text w.args = .ok y ∧
        (x == y) = false ∧ w.before = some x ∧ w.after = some y
    else if id = "COMP-1" ∨ id = "REVERSE-1" then Narrows u a u' b w.args
    else Weakens u a u' b w) := rfl

example : ComparedEvidenceCauses = ∀ (check : Nat → Formula → Evidence → Control Unit)
    (id : String) (a b : Obligation) (before after : UnitK) (q : Formula)
    (found : Evidence × Option String) (r : Goal × Option Finding × Verdict),
    Returns ((comparison_private% evidence) check id a b before after q found) r →
    (∀ f, r.2.1 = some f → f.witness = none ∨ Shown id before a.decl after b.decl f) ∧
      (r.2.2 = .refuted → ∃ f, r.2.1 = some f ∧ Shown id before a.decl after b.decl f) := rfl

example : ComparedEvidenceCauses := comparedEvidenceCauses

example : Compared = fun (old new : UnitK) (a b : Decl Ty) (f : Finding) =>
    (∃ id ∈ ["COMP-1", "COMP-2", "BEHAVIOR"], Shown id old a new b f) ∨
      (∃ id ∈ ["REVERSE-1", "REVERSE-2"], Shown id new b old a f) := rfl

example : SideCause = fun (start : Search.Room) (old new : UnitK) (a b : Obligation)
    (f : Finding) =>
    (Cause old (Search.recordWithReasons a start).1.name a.decl
      (Search.recordWithReasons a start).1 f ∨
    Cause new (Search.recordWithReasons b start).1.name b.decl
      (Search.recordWithReasons b start).1 f) := rfl

example : ComparedFunctionCauses = ∀ (checkRecord : Obligation → Record → Control Bool)
    (checkEvidence : Nat → Formula → Evidence → Control Unit) (a b : Obligation)
    (old new : UnitK) (mutation : Bool) (start : Search.Room) (facts : FunctionReport),
    Returns ((comparison_private% compareFunction) checkRecord checkEvidence a b old new
      mutation start) facts →
    (∀ f ∈ facts.diagnostics, f.witness = none ∨ f.issue.tag = "OPEN" ∨
      Compared old new a.decl b.decl f ∨ SideCause start old new a b f) ∧
    (facts.verdict = .refuted →
      (∃ f ∈ facts.diagnostics, Compared old new a.decl b.decl f) ∨
        ∃ f ∈ facts.diagnostics, f.issue.tag = "NOT_TOTAL") := rfl

example : ComparedFunctionCauses := comparedFunctionCauses

/-! ### The translation, stated and not proven -/

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

example : runtime = fun (unit : UnitK) =>
    ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩ := rfl

example : bound = fun (d : Decl Ty) (args : List Value) =>
    (d.params.map (·.1.text)).zip args := rfl

example : WellTyped = fun (d : Decl Ty) (args : List Value) =>
    args.length = d.params.length ∧
      ∀ p ∈ d.params.zip args, (evaluator_private% valueMatches) p.1.2 p.2 = true := rfl

example : readPre = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (fuel : Nat) =>
    (checkClauses (runtime unit) fuel d.name d (bound d args) true).run fuel := rfl

example : readPost = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (result : Value)
    (fuel : Nat) =>
    (checkClauses (runtime unit) fuel d.name d (("result", result) :: bound d args) false).run
      fuel := rfl

example : Admitted = fun (unit : UnitK) (d : Decl Ty) (args : List Value) =>
    WellTyped d args ∧ ∃ fuel left, readPre unit d args fuel = .ok ((), left) := rfl

example : Allowed = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (result : Value) =>
    (evaluator_private% valueMatches) d.output result = true ∧
      ∃ fuel left, readPost unit d args result fuel = .ok ((), left) := rfl

-- A structure: its fields are written out as what it implies and what gives it.
example : ∀ (unit : UnitK) (d : Decl Ty), SourceStrict unit d ↔
    (∃ args, Admitted unit d args) ∧
    (∀ args, WellTyped d args →
      ∃ fuel, ∀ e, readPre unit d args fuel = .error e → e.tag ≠ "EVAL_LIMIT") ∧
    (∀ args, Admitted unit d args →
      ∃ fuel result left, (invoke (runtime unit) fuel d.name d args).run fuel = .ok (result, left)) ∧
    (∀ args result, Admitted unit d args →
      (evaluator_private% valueMatches) d.output result = true →
      ∃ fuel, ∀ e, readPost unit d args result fuel = .error e → e.tag ≠ "EVAL_LIMIT") ∧
    (∀ args fuel e, WellTyped d args → readPre unit d args fuel = .error e →
      e.tag = "PRECONDITION" ∨ e.tag = "EVAL_LIMIT") ∧
    (∀ args fuel, Admitted unit d args →
      match (invoke (runtime unit) fuel d.name d args).run fuel with
      | .ok (result, _) => (evaluator_private% valueMatches) d.output result = true
      | .error e => e.tag = "EVAL_LIMIT") ∧
    (∀ args result fuel e, Admitted unit d args →
      (evaluator_private% valueMatches) d.output result = true →
      readPost unit d args result fuel = .error e →
      e.tag = "POSTCONDITION" ∨ e.tag = "EVAL_LIMIT") ∧
    (∀ args a b, Admitted unit d args → Allowed unit d args a → Allowed unit d args b →
      (a == b) = true) :=
  fun _ _ => ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

example : tableEntries = fun (t : SymbolicTable) (v : Assignment) =>
    ([t.first, t.second].take (t.length.eval v)).map fun e =>
      ⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩ := rfl

example (v : Assignment) (ty : Ty) (x : Sym) (value : Value) : Denotes v ty x value ↔
    match x, value with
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
    | _, _ => False := by
  cases x <;> cases value <;> cases ty <;> simp [Denotes]

example (v : Assignment) (fields : List (String × Ty)) (xs : List (String × Sym))
    (values : Values) : DenotesFields v fields xs values ↔
    match xs, values with
    | [], [] => fields = []
    | (k, x) :: xs, (label, value) :: values =>
      match fields with
      | (_, ty) :: rest => k = label ∧ Denotes v ty x value ∧ DenotesFields v rest xs values
      | [] => False
    | _, _ => False := by
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases values with _ | ⟨⟨label, value⟩, values⟩ <;>
    rcases fields with _ | ⟨⟨name, ty⟩, rest⟩ <;> simp [DenotesFields]

example : EntryAgrees = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (exit : Exit) =>
    match exit with
    | .returned _ => ∃ fuel left, readPre unit d args fuel = .ok ((), left)
    | .outside => ∃ fuel e, readPre unit d args fuel = .error e ∧ e.tag = "PRECONDITION"
    | .fault _ => ∃ fuel e, readPre unit d args fuel = .error e ∧
        e.tag ≠ "PRECONDITION" ∧ e.tag ≠ "EVAL_LIMIT" := by
  funext unit d args exit
  cases exit <;> rfl

example : BodyAgrees = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (v : Assignment)
    (exit : Exit) =>
    match exit with
    | .returned x => ∃ fuel result left,
        (invoke (runtime unit) fuel d.name d args).run fuel = .ok (result, left) ∧
          Denotes v d.output x result ∧ (evaluator_private% valueMatches) d.output result = true
    | _ => ∃ fuel e, (invoke (runtime unit) fuel d.name d args).run fuel = .error e ∧
        e.tag ≠ "EVAL_LIMIT" := by
  funext unit d args v exit
  cases exit <;> rfl

example : PostAgrees = fun (unit : UnitK) (d : Decl Ty) (args : List Value) (v : Assignment)
    (result : Value) (exit : Exit) =>
    match exit with
    | .returned x => (∃ fuel left, readPost unit d args result fuel = .ok ((), left)) ∧
        Denotes v d.output x result
    | .outside => ∃ fuel e, readPost unit d args result fuel = .error e ∧ e.tag = "POSTCONDITION"
    | .fault _ => ∃ fuel e, readPost unit d args result fuel = .error e ∧
        e.tag ≠ "POSTCONDITION" ∧ e.tag ≠ "EVAL_LIMIT" := by
  funext unit d args v result exit
  cases exit <;> rfl

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

example : @PayloadInRange = fun (d : Decl Ty) (v : Assignment) (right : Bool) =>
    match d.output with
    | .outcome (.table ..) _ => True
    | .outcome ty _ =>
      ∃ x, (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v) ty).run'
          (d.inputSlots + if right then d.resultSlots else 0) = .ok x
    | _ => True := rfl

example (d : Decl Ty) (v : Assignment) : PayloadInRange d v = PayloadInRange d v false := rfl

example : ∀ (unit : UnitK) (o : Obligation) (v : Assignment) (args : List Value),
    Agrees unit o v args ↔
    WellTyped o.decl args ∧
    EntryAgrees unit o.decl args (o.model.entry.run v) ∧
    ((o.model.entry.run v).accepted = true →
      BodyAgrees unit o.decl args v (o.model.checkedBody.run v)) ∧
    ((o.model.entry.run v).accepted = true → ∀ result, candidate o.decl v false = .ok result →
      PayloadInRange o.decl v false → PostAgrees unit o.decl args v result (o.model.left.run v)) ∧
    ((o.model.entry.run v).accepted = true → ∀ result, candidate o.decl v true = .ok result →
      PayloadInRange o.decl v true → PostAgrees unit o.decl args v result (o.model.right.run v)) :=
  fun _ _ _ _ => ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

example : Faithful = ∀ (f : Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    ∀ o ∈ tasks, o.notBuilt = false →
      (∀ v w, inputs o.decl v = .ok w → Agrees f.unit o v (w.inputs.map (·.2))) ∧
      (∀ args a b, WellTyped o.decl args →
        (evaluator_private% valueMatches) o.decl.output a = true →
        (evaluator_private% valueMatches) o.decl.output b = true →
        ∃ v w, inputs o.decl v = .ok w ∧ w.inputs.map (·.2) = args ∧
          candidate o.decl v false = .ok a ∧ candidate o.decl v true = .ok b ∧
          PayloadInRange o.decl v false ∧ PayloadInRange o.decl v true) ∧
      (∀ v, (o.model.entry.run v).accepted = true →
        ∃ v' w, inputs o.decl v' = .ok w ∧ (o.model.entry.run v').accepted = true) := rfl

example : Translation = ∀ (f : Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    ∀ o ∈ tasks, o.model.Strict → SourceStrict f.unit o.decl := rfl

example : ∀ (f : Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    tasks.map (·.decl) = f.unit.program.filter (!·.constant) := same_decls

example : Translation → ∀ (pkg cert root : FilePath) (report : Report),
    Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report →
    report.verdict = .proved →
    ∀ d ∈ report.current.unit.program, d.constant = false →
      SourceStrict report.current.unit d := proved_means

/-! ### The command -/

example : @main = fun (args : List String) =>
    match args with
    | command :: rest => run command rest
    | [] => run "" [] := by
  funext args
  cases args <;> rfl
