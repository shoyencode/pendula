import Pendula.Proof.Report

set_option autoImplicit false

namespace Pendula.Proof

open System Pendula.Front Pendula.Snapshot

private def scalar (v : Assignment) (ty : Ty) (slot : Nat) : Except String Value := do
  let some n := v[slot]? | throw "WITNESS_SLOT"
  match ty with
  | .i32 =>
    unless n ≤ 4294967295 do throw "I32_WITNESS"
    return .num (Int.ofNat n - 2147483648)
  | .bool =>
    unless n ≤ 1 do throw "BOOL_WITNESS"
    return .truth (n == 1)
  | _ => throw "SCALAR_WITNESS"

private def tableValue (v : Assignment) (name : String) (slot : Nat) : Except String Value := do
  let some length := v[slot]? | throw "TABLE_WITNESS"
  unless length ≤ TableLayout.capacity do throw "TABLE_WITNESS"
  let mut entries : List TableEntry := []
  for i in [:TableLayout.capacity] do
    let j := slot + TableLayout.entryOffset i
    let some k := v[j]? | throw "TABLE_WITNESS"
    let some q := v[j + 1]? | throw "TABLE_WITNESS"
    let some h := v[j + 2]? | throw "TABLE_WITNESS"
    if i < length then
      unless k ≤ 4294967295 && q ≤ 4294967295 && h ≤ 4294967295 do throw "TABLE_WITNESS"
      let decode := fun n => Int.ofNat n - Int.ofNat TableLayout.zeroI32
      let entry : TableEntry := ⟨decode k, decode q, decode h⟩
      if let some previous := entries.head? then
        unless previous.key < entry.key do throw "TABLE_WITNESS"
      entries := entry :: entries
    else
      unless [k, q, h].all (· == TableLayout.zeroI32) do throw "TABLE_WITNESS"
  return .table name entries.reverse

def inputs (d : Decl Ty) (v : Assignment) : Except String Witness := do
  let xs ← inputBindings d (fromSlots (scalar v) Value.record (tableValue v))
  return {inputs := xs}

def Witness.args (w : Witness) : List String := w.inputs.map (·.2.render)

def candidate (d : Decl Ty) (v : Assignment) (right := false) : Except String Value := do
  let i := d.inputSlots + (if right then d.resultSlots else 0)
  let value := fun ty => (fromSlots (scalar v) Value.record (tableValue v) ty).run' i
  match d.output with
  | .outcome ty reasons =>
    let some tag := v[i + ty.width]? | throw "TAG_WITNESS"
    if tag == 0 then return .success (← value ty)
    let some reason := reasons[tag - 1]? | throw "TAG_WITNESS"
    return .failure reason
  | ty => value ty

private def validateTableSlots (d : Decl Ty) (v : Assignment) (left right : Bool) :
    Except String Unit := do
  let check := fun ty slot => do
    if let .table name .. := ty then discard <| tableValue v name slot
  let mut i := 0
  for (_, ty) in d.params do
    check ty i
    i := i + ty.width
  for (active, slot) in [(left, i), (right, i + d.resultSlots)] do
    if active then
      match d.output with
      | .outcome ty _ => if v[slot + ty.width]? == some 0 then check ty slot
      | ty => check ty slot

private def validateTableWitnesses (o : Obligation) (r : Record) : Control Unit := do
  for (evidence, left, right) in [(r.domain, false, false), (r.violation, false, false),
      (r.undefinedPost, true, false), (r.ambiguous, true, true),
      (r.alternative.getD .unknown, true, false)] do
    if let .witness v := evidence then
      unless witnessShape o.slots v do rejectCertificate "WITNESS_SHAPE"
      if let .error reason := validateTableSlots o.decl v left right then rejectCertificate reason

-- Location, fault kind and clause identity must match independently of
-- the language or formatting of either diagnostic.
private def confirmFault {α : Type} (o : Obligation) (out : Exit) (actual : Except Issue α) :
    Except String Issue := do
  let .fault i := out | throw "FAULT_EXPECTED"
  let some expected := o.sites[i]? | throw "FAULT_SITE"
  let .error observed := actual | throw "FAULT_NOT_REPRODUCED"
  unless expected.tag == observed.tag && expected.location == observed.location &&
      (expected.tag == "OVERFLOW" ||
        (expected.owner == observed.owner && expected.clause == observed.clause)) do
    throw s!"{expected} / {observed}"
  return {expected with detail := observed.detail, observedResult := observed.observedResult}

def functionFinding (d : Decl Ty) (tag goal : String) : Finding :=
  { issue := {tag, owner := some d.name.text, location := some (functionToken d)}
    operation := some d.name.text, obligation := some goal }

def clauseFinding (d : Decl Ty) (tag goal : String) (pre : Bool) (w : Option Witness) : Finding :=
  let f := functionFinding d tag goal
  let labels := (d.clauses.filter (·.pre == pre)).map (·.label)
  let clause := match labels with | [t] => some t | _ => none
  { f with issue := {f.issue with clause, location := clause <|> f.issue.location}
           clauses := labels, witness := w }

private def evidenceStatus (domain : Evidence) : Evidence → String
  | .closed _ => match domain with
    | .witness _ => "PROVED"
    | .closed _ => "VACUOUS"
    | .unknown => "CONDITIONAL"
    | .split .. => "VACUOUS"
  | .witness _ => "REFUTED"
  | .unknown => "INDETERMINATE"
  | .split .. => "INDETERMINATE" -- never asked: see `Record.reported`

def openGoal (d : Decl Ty) (key : String) (goal : Formula) (width : Nat) : Finding :=
  let why := if width > maxSlots then "INPUT_LIMIT"
    else if !goal.bounded then "BRANCH_LIMIT" else "NO_DERIVATION"
  let finding := match key with
    | "domain" => clauseFinding d "OPEN" key true none
    | "defined" | "unique" | "alternative" => clauseFinding d "OPEN" key false none
    | _ => functionFinding d "OPEN" key
  {finding with reason := some why}

-- Recheck witnesses in the concrete evaluator, including both independently
-- permitted results. Rendering receives facts only after these checks.
private def explain (unit : UnitK) (o : Obligation) (r : Record) (strict : Bool) :
    Except String FunctionReport := do
  let d := o.decl
  let mut diagnostics := #[]
  let mut verdict := if strict then Verdict.proved else Verdict.indeterminate
  let mut domain := "INDETERMINATE"
  let mut sample := none
  match r.domain with
  | .witness v =>
    let w ← inputs d v
    (unit.checkCandidate d w.args none).mapError toString
    sample := some w
    domain := "INHABITED"
  | .closed _ =>
    verdict := .refuted
    domain := "EMPTY_DOMAIN"
    diagnostics := diagnostics.push (clauseFinding d domain "domain" true none)
  | .unknown | .split .. => pure ()
  if let .witness v := r.violation then
    verdict := .refuted
    let w ← inputs d v
    let entry := o.model.entry.run v
    let failure := if entry.failed then entry else o.model.checkedBody.run v
    let cause ← confirmFault o failure (unit.run r.name w.args)
    let issue := if entry.failed then {cause with tag := "UNDEFINED_PRE"} else cause
    let mut finding : Finding := {
      issue, operation := some r.name, obligation := some "execution"
      clauses := cause.clause.toList, witness := some w }
    match r.alternative with
    | some (.witness values) =>
      let alt ← candidate d values
      (unit.checkCandidate d w.args (some alt)).mapError toString
      finding := {finding with witness := some {w with allowed := [alt]}}
    | some (.closed _) =>
      let tag := match r.undefinedPost with | .closed _ => "CONTRADICTORY_POST" | _ => "NO_RESULT"
      diagnostics := diagnostics.push (clauseFinding d tag "alternative" false (some w))
    | some .unknown | some (.split ..) => finding := {finding with reason := some "ALTERNATIVE_UNKNOWN"}
    | none => pure ()
    diagnostics := diagnostics.push finding
  if let .witness v := r.undefinedPost then
    verdict := .refuted
    let w ← inputs d v
    let alt ← candidate d v
    let cause ← confirmFault o (o.model.left.run v) (unit.checkCandidate d w.args (some alt))
    diagnostics := diagnostics.push {
      issue := {cause with tag := "UNDEFINED_POST"}
      operation := some r.name, obligation := some "defined", clauses := cause.clause.toList
      witness := some {w with candidate := some alt} }
  if let .witness v := r.ambiguous then
    verdict := .refuted
    let w ← inputs d v
    let a ← candidate d v
    let b ← candidate d v true
    (unit.checkCandidate d w.args (some a)).mapError toString
    (unit.checkCandidate d w.args (some b)).mapError toString
    if a == b then throw "IDENTICAL_RESULTS"
    diagnostics := diagnostics.push (clauseFinding d "NON_UNIQUE" "unique" false
      (some {w with allowed := [a,b]}))
  let status := evidenceStatus r.domain
  let uniqueness := if status r.ambiguous == "PROVED" && status r.violation != "PROVED"
    then "AT_MOST_ONE" else status r.ambiguous
  let mut goals : Array Goal := #[
    ⟨"domain", domain, o.model.domain, true, sample⟩,
    {id := "execution", status := status r.violation, formula := o.model.violation},
    {id := "defined", status := status r.undefinedPost, formula := o.model.undefinedPost},
    {id := "unique", status := uniqueness, formula := o.model.ambiguous}]
  if let some q := o.alternative r.violation then
    let result := match r.alternative with
      | some (.witness _) => "PERMITTED"
      | some (.closed _) => "IMPOSSIBLE"
      | _ => "INDETERMINATE"
    goals := goals.push {id := "alternative", status := result, formula := q, existential := true}
  for g in goals do
    if g.status == "INDETERMINATE" then
      diagnostics := diagnostics.push (openGoal d g.id g.formula o.slots)
  return {decl := d, verdict, goals := goals.toList, diagnostics := diagnostics.toList}

def confirmWith (check : Obligation → Record → Control Bool)
    (unit : UnitK) (o : Obligation) (r : Record) :
    Control FunctionReport := do
  -- A function that was not built has no goal to split, whatever a checker would make of
  -- the formulas that stand for it.
  if o.notBuilt && r.hasSplit then block "BRANCH_LIMIT" r.name else
    if o.tableProfile && o.slots ≤ maxSlots then validateTableWitnesses o r
    let strict ← check o r
    match explain unit o r.reported strict with
    | .error reason => block "EVALUATOR_DISAGREEMENT" s!"{r.name}: {reason}"
    | .ok facts => return facts

/-- The report of a function that was not checked: it says why and claims nothing. -/
def notChecked (d : Decl Ty) (failure : Failure) : FunctionReport :=
  let finding := functionFinding d failure.issue.tag "check"
  { decl := d, verdict := .indeterminate, goals := [], classification := some "LIMIT"
    diagnostics := [{finding with
      issue := {finding.issue with detail := failure.issue.detail}
      reason := some failure.issue.detail}] }

/-- A limit that concerns one function leaves that function alone not checked. -/
def skipLimited (d : Decl Ty) (check : Control FunctionReport) (changes : List Change := []) :
    Control FunctionReport :=
  tryCatch check fun failure =>
    if failure.oneFunction then pure {notChecked d failure with changes} else throw failure

def replayWith (prepare : IO (Obligation → Record → Control Bool))
    (f : Frozen) (cert : Certificate) : Control Report := do
  unless cert.format == certificateFormat (formatFor f) cert.records && cert.snapshot == f.id do
    rejectCertificate "SNAPSHOT_OR_PROFILE"
  let subject ← sha256 f.unit.render
  unless subject == cert.subject do rejectCertificate "K_SUBJECT"
  let tasks ← liftM (IO.ofExcept (obligations f) : IO (List Obligation))
  unless tasks.map (·.decl.name.text) == cert.records.map (·.name) do
    rejectCertificate "ROOT_INVENTORY"
  let check ← prepare
  let mut functions := #[]
  for o in tasks, r in cert.records do
    functions := functions.push (← skipLimited o.decl (confirmWith check f.unit o r))
  return {current := f, subject, functions := functions.toList}

private def readProof (path : FilePath) : Control String := do
  let info ← path.symlinkMetadata
  if info.byteSize.toNat > maxCertificateBytes then rejectCertificate "CERT_SIZE"
  readRegular path

def verifyWith (prepare : IO (Obligation → Record → Control Bool))
    (pkg cert root : FilePath) : Control Report := do
  let f ← reopen pkg
  requireCurrent f root
  try
    let text ← readProof cert
    let .ok c := Certificate.decode text (some (formatFor f)) | rejectCertificate "FORMAT"
    let report ← replayWith prepare f c
    unless (← readProof cert) == text do rejectCertificate "CHANGED"
    requireUnchanged f pkg root
    return report
  catch failure =>
    throw (failure.inUnit f.unit)

end Pendula.Proof
