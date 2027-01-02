import Pendula.Proof.ReplayCore
import Pendula.Proof.Search

set_option autoImplicit false

namespace Pendula.Proof.Comparison

open Pendula.Front Pendula.Snapshot

private def differences (kind : String) (before after : List (String × String)) : List Change :=
  let keys := (before.map Prod.fst ++ after.map Prod.fst).eraseDups
  keys.filterMap fun name =>
    let x := before.lookup name
    let y := after.lookup name
    if x == y then none else some ⟨kind, name, x, y⟩

private def contextChanges (a b : Frozen) : List Change :=
  let imports := fun (f : Frozen) => f.sources.map fun s =>
    (s.name.text, String.intercalate "," (s.imports.map (·.text)))
  let constants := fun (f : Frozen) => f.unit.program.filterMap fun d =>
    if d.constant then some (d.name.text, d.body.render) else none
  let values := fun (f : Frozen) => f.unit.constants.map fun (k,v) => (k, v.render)
  let records := fun (f : Frozen) => f.unit.records.map fun r => (r.name.text, r.render)
  differences "imports" (imports a) (imports b) ++
    differences "record" (records a) (records b) ++
    differences "constant" (constants a) (constants b) ++
    differences "value" (values a) (values b)

private def contractChanges (a b : Decl Ty) : List Change :=
  let clauses := fun (d : Decl Ty) (pre : Bool) =>
    (d.clauses.filter (·.pre == pre)).map fun c => (c.label.text, c.expr.render)
  let order := fun (d : Decl Ty) => String.intercalate "," (d.clauses.map (·.label.text))
  differences "requires" (clauses a true) (clauses b true) ++
    differences "ensures" (clauses a false) (clauses b false) ++
    differences "order" [(a.name.text, order a)] [(b.name.text, order b)] ++
    differences "body" [(a.name.text, a.body.render)] [(b.name.text, b.body.render)]

private def sameSignature (a b : Decl Ty) : Bool :=
  let params := fun (d : Decl Ty) => d.params.map fun (t,ty) => (t.text,ty)
  params a == params b && a.output == b.output

-- Compare only the three checked prerequisites, not strict result uniqueness.
private def prerequisiteVerdict (r : Record) : Verdict :=
  match r.domain, r.violation, r.undefinedPost with
  | .closed _, _, _ | .split .., _, _ | _, .witness _, _ | _, _, .witness _ => .refuted
  | .witness _, violation, defined =>
    if violation.isClosed && defined.isClosed then .proved else .indeterminate
  | .unknown, _, _ => .indeterminate

private def prerequisiteProblems (facts : FunctionReport) (reasons : List (String × String))
    (baseline : Bool) : List Finding :=
  (facts.diagnostics.filter (·.obligation != some "unique")).map fun f =>
    let reason := if f.issue.tag == "OPEN" then
        (f.obligation.bind fun key => reasons.lookup key) <|> f.reason
      else f.reason
    {f with baseline, reason}

private def permitted (m : Model) : Formula :=
  m.left.query fun e => .lit e.accepted

-- The slot numbering is identical once the signatures have been compared.
-- These are the counterexample predicates, not the implications themselves.
-- Project rejected exits directly. Negating a whole disjunction of accepted
-- paths would multiply unrelated branches before the arithmetic check.
def lostDomain (a b : Model) : Formula :=
  .both a.domain (b.entry.query fun e => .lit (!e.accepted))

def lostGuarantee (a b : Model) : Formula :=
  .both a.domain (.both (permitted b) (a.left.query fun e => .lit (!e.accepted)))

deriving instance BEq for Lin, Row, Formula

-- Both versions see the same inputs. When a guard is identical, pair its
-- true paths and its false paths instead of considering impossible cross-pairs.
private def differentPaths (a b : Flow) : Formula :=
  match a with
  | .stop x => if x.accepted then b.query x.different else .lit false
  | .restrict g y => .both g (differentPaths y b)
  | .branch g y n =>
    let (yes, no) := match b with
      | .branch h t f => if g == h then (t,f) else (b,b)
      | _ => (b,b)
    .either (.both g (differentPaths y yes)) (.both (.neg g) (differentPaths n no))

private def differentBody (a b : Model) : Formula :=
  .both a.domain (.both b.domain (differentPaths a.checkedBody b.checkedBody))

-- The count of `differentBody`, which pairs the paths of two bodies.
private def chargePaths : Flow → Flow → Nat → Option Nat
  | .stop x, b, room =>
    if x.accepted then chargeQuery (fun y => chargeNodes (formulaSize (x.different y))) b room
    else chargeNodes 1 room
  | .restrict g y, b, room => do chargePaths y b (← chargeNodes (1 + formulaSize g) room)
  | .branch g y n, b, room => do
    let room ← chargeNodes (4 + 2 * formulaSize g) room
    let (yes, no) := match b with
      | .branch h t f => if g == h then (t,f) else (b,b)
      | _ => (b,b)
    chargePaths n no (← chargePaths y yes room)

/-- Whether the formula that compares the two bodies has at most `cap` nodes. -/
def bodiesFit (a b : Model) (cap : Nat := maxFormulaSize) : Bool := Option.isSome do
  let one := fun (_ : Exit) room => chargeNodes 1 room
  let x := cap - (← chargeQuery one a.entry cap)
  let y := cap - (← chargeQuery one b.entry cap)
  chargePaths a.checkedBody b.checkedBody (← chargeNodes (2 + x + y) cap)

-- Over the budget, only this comparison stays open, with `BRANCH_LIMIT`.
private def comparedBody (a b : Model) : Formula :=
  if bodiesFit a b then differentBody a b else overBudget

-- The comparison of two bodies over the budget is not searched.
private def searched (id : String) (a b : Obligation) (q : Formula) (room : Search.Room := {}) :
    Evidence × Option String :=
  Search.searchBuilt (id != "BEHAVIOR" || bodiesFit a.model b.model) a.slots q room

private def evidence (check : Nat → Formula → Evidence → Control Unit) (id : String) (a b : Obligation)
    (before after : UnitK) (q : Formula)
    (found : Evidence × Option String := searched id a b q) :
    Control (Goal × Option Finding × Verdict) := do
  let (answer, reason) := found
  let reverse := id.startsWith "REVERSE"
  let isDomain := id == "COMP-1" || id == "REVERSE-1"
  if let .unknown := answer then
    let finding := {openGoal b.decl id q a.slots with reason, baseline := reverse}
    return ({id, status := "INDETERMINATE", formula := q}, some finding, .indeterminate)
  check a.slots q answer
  let .witness v := answer | return ({id, status := "PROVED", formula := q}, none, .proved)
  let .ok w := inputs a.decl v | block "EVALUATOR_DISAGREEMENT" id
  let mut witness := w
  let mut site := none
  if id == "BEHAVIOR" then
    let .ok x := before.run a.decl.name.text w.args | block "EVALUATOR_DISAGREEMENT" id
    let .ok y := after.run b.decl.name.text w.args | block "EVALUATOR_DISAGREEMENT" id
    if x == y then block "EVALUATOR_DISAGREEMENT" id
    witness := {w with before := some x, after := some y}
  else if isDomain then
    let .ok _ := before.checkCandidate a.decl w.args none | block "EVALUATOR_DISAGREEMENT" id
    let .error e := after.checkCandidate b.decl w.args none | block "EVALUATOR_DISAGREEMENT" id
    unless e.tag == "PRECONDITION" do block "EVALUATOR_DISAGREEMENT" id
    site := e.clause
  else
    let .ok y := candidate b.decl v | block "EVALUATOR_DISAGREEMENT" id
    let .ok _ := after.checkPost b.decl w.args y | block "EVALUATOR_DISAGREEMENT" id
    let .error e := before.checkCandidate a.decl w.args (some y) | block "EVALUATOR_DISAGREEMENT" id
    unless e.tag == "POSTCONDITION" do block "EVALUATOR_DISAGREEMENT" id
    site := e.clause
    witness := {w with candidate := some y}
  let finding : Finding := {
    issue := {tag := id, owner := some b.decl.name.text, location := site <|> some (functionToken b.decl), clause := site}
    operation := some b.decl.name.text, obligation := some id, witness := some witness
    clauses := site.toList, baseline := if isDomain then reverse else id == "COMP-2" }
  return ({id, status := "REFUTED", formula := q, witness := some witness}, some finding, .refuted)

/-- Once a function is `refuted`, a limit of its own hides nothing found before: `unchecked` says
what it interrupted. -/
def openAtLimit {α : Type} (refuted : Bool) (unchecked : Failure → α) (check : Control α) : Control α :=
  tryCatch check fun failure =>
    if failure.oneFunction && refuted then pure (unchecked failure) else throw failure

private def openComparison (d : Decl Ty) (id : String) (q : Formula) (failure : Failure) :
    Goal × Option Finding × Verdict :=
  let finding := functionFinding d failure.issue.tag id
  ({id, status := "INDETERMINATE", formula := q},
    some {finding with issue := {finding.issue with detail := failure.issue.detail}}, .indeterminate)

private def compareFunction (checkRecord : Obligation → Record → Control Bool)
    (checkEvidence : Nat → Formula → Evidence → Control Unit) (a b : Obligation)
    (old current : UnitK) (mutation : Bool) (start : Search.Room := {}) : Control FunctionReport := do
  let changes := contractChanges a.decl b.decl
  let (oldRecord, oldReasons) := Search.recordWithReasons a start
  let (newRecord, newReasons) := Search.recordWithReasons b start
  let oldFacts ← confirmWith checkRecord old a oldRecord
  let oldStatus := prerequisiteVerdict oldRecord
  let newFacts ← openAtLimit (oldStatus == .refuted) (notChecked b.decl)
    (confirmWith checkRecord current b newRecord)
  let status := oldStatus.combine (prerequisiteVerdict newRecord)
  if status != .proved then
    -- Keep one declaration and its goals for coverage, but report both sides.
    let baseline := oldStatus == status
    let facts := if baseline then oldFacts else newFacts
    let d := facts.decl
    let problems := prerequisiteProblems oldFacts oldReasons true ++
      prerequisiteProblems newFacts newReasons false
    let mut classification := if status == .refuted then "PREREQUISITE_REFUTED"
      else if problems.any (fun x => x.reason.any (·.endsWith "_LIMIT")) then "LIMIT"
      else "PROOF_NOT_FOUND"
    if mutation && oldStatus == .proved && changes.all (·.kind == "body") &&
        old.renderConstants == current.renderConstants then
      if let .witness v := newRecord.violation then
        let .ok w := inputs a.decl v | block "EVALUATOR_DISAGREEMENT" d.name.text
        if let .ok _ := old.run a.decl.name.text w.args then
          if let .error issue := current.run b.decl.name.text w.args then
            if ["POSTCONDITION", "PRECONDITION", "OVERFLOW"].contains issue.tag then
              classification := "DIFFERENT_EXCLUDED"
    let failure := {functionFinding d "NOT_TOTAL" "refinement" with baseline}
    return {
      decl := d, verdict := status, goals := facts.goals.filter (·.id != "unique")
      diagnostics := failure :: problems
      changes, baseline, classification := some classification }
  let mut goals := #[]
  let mut findings := #[]
  let mut result := Verdict.proved
  let mut classification := if mutation then "EQUIVALENT" else "COMPATIBLE"
  let mut requests := [("COMP-1", lostDomain a.model b.model), ("COMP-2", lostGuarantee a.model b.model)]
  if mutation then
    requests := requests ++ [("REVERSE-1", lostDomain b.model a.model),
      ("REVERSE-2", lostGuarantee b.model a.model), ("BEHAVIOR", comparedBody a.model b.model)]
  -- The splits of all the comparisons of a function share one budget.
  let mut room := start
  -- The limit that stopped the comparisons of a refuted function: the next ones are not run.
  let mut met : Option Failure := none
  for (id, q) in requests do
    let found := Search.withCounterexample start room (searched id a b q ·)
    room := room.after q found.1
    let compared := if id.startsWith "REVERSE" then
      evidence checkEvidence id b a current old q found
    else evidence checkEvidence id a b old current q found
    let answered ← match met with
      | some failure => pure (Except.error failure)
      | none => openAtLimit (result == .refuted) Except.error (Except.ok <$> compared)
    if let .error failure := answered then met := some failure
    let (goal, finding, status) := match answered with
      | .ok answer => answer
      | .error failure => openComparison b.decl id q failure
    goals := goals.push goal
    if let some f := finding then findings := findings.push f
    if status == .refuted && result != .refuted then
      classification := if !mutation then "BREAKING" else if id.startsWith "COMP" then "CONTRACT_BREAKING"
        else if id.startsWith "REVERSE" then "CONTRACT_CHANGED" else "DIFFERENT_ALLOWED"
    result := result.combine status
  if result == .indeterminate then
    classification := if findings.any (fun x => x.reason.any (·.endsWith "_LIMIT")) then
      "LIMIT" else "PROOF_NOT_FOUND"
  return {
    decl := b.decl, verdict := result, goals := goals.toList
    diagnostics := findings.toList, changes, classification := some classification }

private def structural (old : Decl Ty) (newDecl : Option (Decl Ty)) : FunctionReport :=
  let kind := if newDecl.isSome then "SIGNATURE_CHANGED" else "REMOVED"
  let d := newDecl.getD old
  let f := {functionFinding d kind "signature" with baseline := newDecl.isNone}
  let change : Change := ⟨"signature", old.name.text, some (old.render false), newDecl.map (·.render false)⟩
  { decl := d, verdict := .refuted, goals := [], diagnostics := [f], changes := [change]
    classification := some kind, baseline := newDecl.isNone }

private def requireComparable (f : Frozen) : Control Unit := do
  unless f.unit.tables.isEmpty do
    throw <| ({issue := {tag := "TABLE_COMPARISON_UNSUPPORTED"}} : Failure).inUnit f.unit

abbrev Checks := (Obligation → Record → Control Bool) × (Nat → Formula → Evidence → Control Unit)

/-- How the comparison of one function is run: with which room for splits, and again or not. -/
abbrev Attempt := (Search.Room → Control FunctionReport) → Control FunctionReport

def analyzeWith (prepareChecks : IO Checks) (old current : Frozen) (mutation : Bool)
    (attempt : Attempt := fun run => run {}) : Control Report := do
  requireComparable old
  requireComparable current
  let original ← liftM (IO.ofExcept (obligations old) : IO (List Obligation))
  let proposed ← if current.unit.program.all (·.constant) then pure []
    else liftM (IO.ofExcept (obligations current) : IO (List Obligation))
  let (checkRecord, checkEvidence) ← prepareChecks
  let mut functions := #[]
  for a in original do
    let matchName := proposed.find? (·.decl.name.text == a.decl.name.text)
    match matchName with
    | some b =>
      if sameSignature a.decl b.decl then
        functions := functions.push
          (← skipLimited b.decl (changes := contractChanges a.decl b.decl) <| attempt fun room =>
            compareFunction checkRecord checkEvidence a b old.unit current.unit mutation room)
      else functions := functions.push (structural a.decl (some b.decl))
    | none => functions := functions.push (structural a.decl none)
  let added := proposed.filterMap fun o =>
    if original.any (·.decl.name.text == o.decl.name.text) then none
    else some (Change.mk "added" o.decl.name.text none (some (o.decl.render false)))
  return {
    current, subject := ← sha256 current.unit.render, functions := functions.toList
    baseline := some old, changes := contextChanges old current ++ added }

def compareFilesWith (prepareChecks : IO Checks) (baseline proposal : System.FilePath)
    (mutation : Bool) (attempt : Attempt := fun run => run {}) : Control Report := do
  let old ← reopen baseline
  requireComparable old
  let current ← if mutation then do
    match ← prepare proposal with
    | .ok f => pure f
    | .error issue => throw {issue, classification := some "COMPILE_ERROR"}
  else liftM (reopen proposal)
  let report ← analyzeWith prepareChecks old current mutation attempt
  requirePackage old baseline
  if mutation then requireCurrent current proposal else requirePackage current proposal
  return report

end Pendula.Proof.Comparison
