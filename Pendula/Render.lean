import Pendula.Diagnostics
import Pendula.Proof.ComparisonCore

set_option autoImplicit false

namespace Pendula.Diagnostics

open Lean (Json toJson)
open Pendula.Front Pendula.Proof

def schemaVersion := "1.0"
def tableSchemaVersion := "1.3"

private def linear (p : Lin) : String := Id.run do
  let mut terms := #[]
  for n in p.coeff, i in [:p.coeff.length] do
    if n > 0 then terms := terms.push (if n == 1 then s!"v{i}" else s!"{n}*v{i}")
  if p.bias > 0 || terms.isEmpty then terms := terms.push (toString p.bias)
  return String.intercalate " + " terms.toList

-- Name repeated subexpressions so a contract with several cases does not
-- expand into a single line of tens of thousands of characters.
private structure Terms where
  names : Std.HashMap String String := {}
  defs : Array String := #[]

private def intern (term : String) : StateM Terms String := do
  let s ← get
  if let some id := s.names[term]? then return id
  let id := s!"g{s.defs.size}"
  set (Terms.mk (s.names.insert term id) (s.defs.push s!"{id} := {term}"))
  return id

private def math (f : Formula) : StateM Terms String := do
  match f with
  | .lit b => return toString b
  | .test r => intern s!"{linear r.lhs} <= {linear r.rhs}"
  | .neg a => intern s!"not {← math a}"
  | .both a b => intern s!"{← math a} and {← math b}"
  | .either a b => intern s!"{← math a} or {← math b}"

private def statement (d : Decl Ty) (built : Bool) (g : Goal) : String :=
  if !built then "not built: over the size budget of one formula" else
  let vars := s!"v0..v{d.totalSlots - 1} : Nat"
  let (root, terms) := (math g.formula).run {}
  let conclusion := if g.existential then s!"exists {vars}, {root}" else s!"forall {vars}, not {root}"
  String.intercalate "\n    " (conclusion :: terms.defs.toList)

private partial def variableNames (name : String) (ty : Ty) : List String :=
  match ty with
  | .record _ fields => fields.flatMap fun (key, fieldTy) => variableNames (name ++ "." ++ key) fieldTy
  | .table _ capacity _ =>
    s!"{name}.length" :: (List.range capacity).flatMap (fun i =>
      ["key", "quantite", "titulaire"].map fun field => s!"{name}[{i}].{field}")
  | .outcome payload reasons =>
    let tags := reasons.mapIdx fun j reason => s!"{j+1}={reason}"
    variableNames (name ++ ".payload") payload ++ [s!"{name}.tag (0=ok, {String.intercalate ", " tags})"]
  | _ => [s!"encode({name}:{ty})"]

private def variables (d : Decl Ty) : List String := Id.run do
  let mut vars := #[]
  for (t, ty) in d.params do
    for label in variableNames t.text ty do
      vars := vars.push s!"v{vars.size} = {label}"
  for name in ["result", "otherResult"], i in [:2] do
    let slot := d.inputSlots + i * d.resultSlots
    for (label, j) in (variableNames name d.output).zipIdx do
      vars := vars.push s!"v{slot+j} = {label}"
  return vars.toList

private def hasRecords (r : Report) : Bool :=
  !r.current.unit.records.isEmpty || r.baseline.any (!·.unit.records.isEmpty)

private def assumptions (o : Options) (r : Report) := [
  if !r.current.unit.tables.isEmpty then "K/2 pure-tables-v1"
  else if hasRecords r then "K/2 pure-records-v1" else "K/2 pure-i32-v1",
  "I32: v = value + 2147483648, 0 <= v <= 4294967295",
  "Bool: false = 0, true = 1", "as_int: Int", "Result: tag 0 = ok",
  if o.pilot.isSome then
    o.localize "Pilote expérimental : supposés corrects, frontal, lecteur K/2, traduction symbolique, encodages hôte, contrôleur Pendula et son évaluateur en Lean."
      "Experimental pilot: trusted front end, K/2 reader, symbolic translation, host encodings, Pendula checker and its Lean evaluator."
  else
    o.localize "Supposés corrects : analyseur, lecteur K/2, traduction symbolique, réification, noyau Lean et hôte."
      "Trusted: parser, K/2 reader, symbolic translation, reification, Lean kernel and host."]

private def budgets (o : Options) : List (String × Nat) :=
  let common := [("slots", maxSlots), ("copiesPerBranch", maxCopies),
    ("certificateBytes", maxCertificateBytes), ("branches", maxBranches), ("rowsPerBranch", maxRows),
    ("formulaNodes", maxFormulaNodes), ("symbolicSteps", maxSymbolicSteps)]
  let engine := match o.pilot with
    | none => [("kernelSteps", maxKernelSteps), ("kernelDepth", maxKernelDepth)]
    | some limits => [("pilotVisits", limits.visits), ("pilotVisitsPerCall", limits.visitsPerCall),
        ("pilotWorkItems", limits.workItems), ("pilotFormulaDepth", limits.formulaDepth),
        ("pilotVectorItems", maxVectorItems)]
  common ++ engine ++ [("boundPairs", maxBoundPairs)]

-- Whether the formula of a goal was built. A report does not keep the mark that the reader
-- puts on a function over the budget, so the verbose output reads the snapshots again.
private def builtGoals (o : Options) (r : Report) : FunctionReport → Goal → Bool :=
  if !o.verbose then fun _ _ => true else
  let read := fun (f : Snapshot.Frozen) => (obligations f).toOption.getD []
  let now := read r.current
  let old := (r.baseline.map read).getD []
  fun f g =>
    let named := fun (side : List Obligation) => side.find? (·.decl.name.text == f.decl.name.text)
    !((named (if f.baseline then old else now)).any (·.notBuilt)) &&
      !(g.id == "BEHAVIOR" && (named old).any fun a => (named now).any fun b =>
        !Comparison.bodiesFit a.model b.model)

private def goalJson (o : Options) (d : Decl Ty) (built : Bool) (g : Goal) : Json :=
  let base := [("id", toJson (obligationKey g.id)), ("status", toJson g.status),
    ("witness", toJson (g.witness.map witnessJson))]
  if !o.verbose then Json.mkObj base
  else Json.mkObj (base ++ [("statement", toJson (statement d built g)),
    ("quantifier", toJson (if g.existential then "exists" else "forall_not"))])

private def functionJson (o : Options) (src : List Snapshot.Input) (f : FunctionReport)
    (tables : Bool) (built : Goal → Bool) : Json :=
  let d := f.decl
  let clauses := d.clauses.map fun c => Json.mkObj [
    ("label", toJson c.label.text), ("kind", toJson (if c.pre then "requires" else "ensures")),
    ("location", locationJson src c.label), ("expression", toJson c.expr.render)]
  let fields := [("name", toJson d.name.text), ("status", toJson f.verdict.label),
    ("sourceVersion", .str (if f.baseline then "baseline" else "current")),
    ("location", locationJson src (functionToken d)), ("clauses", toJson clauses),
    ("obligations", toJson (f.goals.map fun g => goalJson o d (built g) g)), ("changes", toJson f.changes),
    ("classification", toJson f.classification)] ++
    (if tables then [("slots", toJson d.totalSlots)] else [])
  if !o.verbose then Json.mkObj fields
  else Json.mkObj (fields ++ [("variables", toJson (variables d)), ("resolved", toJson (d.render true))])

private def coverage (functions : List FunctionReport) (comparison : Bool) : Json := Id.run do
  let goals := functions.flatMap (·.goals)
  -- A function that K/2 did not check has no goal: each property counts it as open.
  let unchecked := (functions.filter fun f => f.goals.isEmpty && f.classification == some "LIMIT").length
  let every := if unchecked == 0 || comparison then [] else ["domain", "execution", "defined", "unique"]
  let groups := (goals.map (·.id) ++ every).eraseDups.map fun id =>
    -- Only some functions have an alternative.
    let statuses := (goals.filter (·.id == id)).map (·.status) ++
      List.replicate (if id == "alternative" then 0 else unchecked) "INDETERMINATE"
    let counts := statuses.eraseDups.map fun status =>
      (status, toJson (statuses.filter (· == status)).length)
    (obligationKey id, Json.mkObj [("total", toJson statuses.length), ("counts", Json.mkObj counts)])
  return Json.mkObj [
    ("functions", toJson functions.length),
    ("withPostconditions", toJson (functions.filter (fun f => f.decl.clauses.any (!·.pre))).length),
    ("byProperty", Json.mkObj groups)]

private def baseFields (o : Options) (command status : String) (exitCode : UInt32)
    (records := false) (tables := false) :=
  [("schemaVersion", toJson (if tables then tableSchemaVersion else if records then "1.1" else schemaVersion)),
   ("command", toJson command),
   ("language", toJson (o.localize "fr" "en")), ("verbose", toJson o.verbose),
   ("host", toJson System.Platform.target), ("target", .str "K/2"),
   ("status", toJson status), ("exitCode", toJson exitCode.toNat),
   ("publication", .bool false)]

private def scope (r : Report) :=
  if r.baseline.isSome then "baseline-functions" else "library"

private def limitsJson (o : Options) := Json.mkObj ((budgets o).map fun (k,v) => (k, toJson v))

private def recordJson (d : RecordDecl) : Json :=
  let fields := d.fields.map fun (t, ty) => Json.mkObj [("name", .str t.text), ("type", .str ty.render)]
  Json.mkObj [("name", .str d.name.text), ("fields", toJson fields)]

private def tableFields (unit : UnitK) (snapshotProfile : String) : List (String × Json) :=
  [("snapshotProfile", .str snapshotProfile), ("tables", toJson (unit.tables.map fun t =>
    Json.mkObj [("name", .str t.name.text), ("capacity", toJson t.capacity),
      ("payload", .str t.payload.text)]))]

def reportJson (o : Options) (command : String) (r : Report) : Json := Id.run do
  let current := r.current
  let sources := fun old => (if old then r.baseline.getD current else current).package.inputs
  let verdict := r.verdict
  let records := hasRecords r
  let tables := !current.unit.tables.isEmpty
  let built := builtGoals o r
  let profile := if r.baseline.isNone then formatFor current
    else if records then "K/2:pure-total-comparison/2" else "K/2:pure-total-comparison/1"
  let mut fields := baseFields o command verdict.label verdict.code records tables ++ [
    ("scope", toJson (scope r)), ("approval", .str "unchecked"),
    ("profile", toJson profile),
    ("snapshot", toJson current.id),
    ("subject", toJson r.subject), ("baseline", toJson (r.baseline.map (·.id))),
    ("compilation", .str "SUCCEEDED"), ("tests", .str "NOT_RUN"), ("changes", toJson r.changes),
    ("coverage", coverage r.functions r.baseline.isSome),
    ("functions", toJson (r.functions.map fun f => functionJson o (sources f.baseline) f tables (built f))),
    ("diagnostics", toJson (r.findings.map fun f => findingJson o (sources f.baseline) f))]
  if records then
    fields := fields ++ [("records", toJson (current.unit.records.map recordJson)),
      ("baselineRecords", toJson (r.baseline.map fun f => f.unit.records.map recordJson))]
  if tables then
    fields := fields ++ tableFields current.unit current.package.profile
  if o.verbose then
    fields := fields ++ [("assumptions", toJson (assumptions o r)), ("axioms", .arr #[]),
      ("budgets", limitsJson o),
      ("toolchain", toJson Lean.versionString),
      ("constants", toJson current.unit.renderConstants),
      ("baselineK", toJson (r.baseline.map (·.unit.render))),
      ("imports", toJson (current.sources.map fun s => Json.mkObj [
        ("module", toJson s.name.text), ("imports", toJson (s.imports.map (·.text)))]))]
    unless tables do fields := fields ++ [("snapshotProfile", toJson current.package.profile)]
  return Json.mkObj fields

private def changeText (change : Change) : String :=
  s!"  {change.kind} {change.name}: {change.oldValue.getD "-"} -> {change.newValue.getD "-"}"

def reportText (o : Options) (r : Report) : String := Id.run do
  let tr := o.localize
  let summary := match r.baseline, r.verdict with
    | some _, .proved => tr "Les propriétés comparées sont préservées pour les fonctions de référence."
        "The compared properties are preserved for the baseline functions."
    | none, .proved => tr "Toutes les obligations du profil strict sont établies." "All strict profile obligations hold."
    | _, .refuted => tr "Au moins une exigence n'est pas satisfaite." "At least one requirement failed."
    | _, .indeterminate => tr "Le contrôle reste incomplet." "The check is incomplete."
  let mut lines := #[summary]
  let built := builtGoals o r
  for f in r.findings do
    let src := if f.baseline then r.baseline.getD r.current else r.current
    lines := lines.push (findingText o src.package.inputs f r.baseline.isSome)
    if f.issue.tag == "NON_UNIQUE" && r.functions.any (fun item =>
        f.operation == some item.decl.name.text &&
        item.goals.any (fun g => g.id == "execution" && g.status == "PROVED")) then
      lines := lines.push (tr "  Le corps respecte les clauses. Elles ne fixent pas un résultat unique."
        "  The implementation satisfies the clauses. They do not specify a unique result.")
  for change in r.changes do lines := lines.push (changeText change)
  if o.verbose then
    lines := lines.push s!"{tr "Hypothèses" "Assumptions"}: {String.intercalate "; " (assumptions o r)}"
    lines := lines.push s!"{tr "Limites" "Limits"}: {String.intercalate ", " ((budgets o).map fun (k,v) => s!"{k}={v}")}"
    lines := lines.push (tr "Profil de capture : " "Snapshot profile: " ++ r.current.package.profile)
    if let some old := r.baseline then
      lines := lines.push s!"baseline={old.id}"
      lines := lines.push old.unit.render
    for d in r.current.unit.records do lines := lines.push d.render
    for d in r.current.unit.tables do lines := lines.push d.render
    for item in r.current.unit.renderConstants do lines := lines.push item
    for src in r.current.sources do
      lines := lines.push s!"module {src.name.text} imports=[{String.intercalate "," (src.imports.map (·.text))}]"
  for f in r.functions do
    let d := f.decl
    let states := f.goals.map (fun g => s!"{g.id}={g.status}")
    let labels := String.intercalate "," (d.clauses.map (·.label.text))
    if o.verbose then
      lines := lines.push s!"{d.name.text} [{labels}] {String.intercalate " " states}"
      lines := lines.push (d.render true)
      lines := lines.push ("  " ++ String.intercalate "; " (variables d))
      for g in f.goals do
        lines := lines.push s!"  {obligationKey g.id} [{g.status}] : {statement d (built f g) g}"
    else if r.baseline.isSome then lines := lines.push s!"{d.name.text} : {String.intercalate " " states}"
    if let some kind := f.classification then lines := lines.push s!"  {kind}"
    for change in f.changes do lines := lines.push (changeText change)
  let marker := if r.baseline.isSome then "comparison" else "strict"
  if o.verbose then
    lines := lines.push s!"snapshot={r.current.id}\nsubject={r.subject}\nhost={System.Platform.target} scope={scope r} axioms=[]"
  lines := lines.push s!"K/2 {marker}={r.verdict.label} approval=unchecked publication=NO"
  return String.intercalate "\n" lines.toList

def failureJson (o : Options) (command : String) (failure : Failure)
    (unit : Option UnitK := none) : Json :=
  let status := if failure.exitCode == 3 then "CERT_REJECTED"
    else if failure.exitCode == 2 then "INDETERMINATE" else "ERROR"
  let reason := if status == "CERT_REJECTED" && failure.issue.detail == "TABLE_WITNESS" then
    some "TABLE_WITNESS"
    else if command == "prove" && unit.isSome && failure.issue.tag == "SYMBOLIC_LIMIT" then
      some "SYMBOLIC_LIMIT"
    else none
  let item := fun (issue : Issue) => findingJson o [] {issue, reason} status
  -- One diagnostic for each function that the failure names, or one without a name.
  let diagnostics := if failure.limited.isEmpty then [item failure.issue] else
    failure.limited.map fun (name, detail) => item {failure.issue with owner := some name, detail}
  let records := match failure.issue.observedResult with
    | some (.record ..) | some (.success (.record ..)) => true
    | _ => false
  let tables := unit.toList.flatMap fun u =>
    tableFields u Snapshot.tableProfile ++ [("records", toJson (u.records.map recordJson))]
  Json.mkObj (baseFields o command status failure.exitCode records unit.isSome ++ tables ++ [
    ("diagnostics", toJson diagnostics), ("classification", toJson failure.classification)] ++
    (if o.verbose then [("budgets", limitsJson o)] else []))

def outputJson (o : Options) (command result : String) : Json :=
  Json.mkObj (baseFields o command "OK" 0 ++ [("result", toJson result),
    ("diagnostics", .arr #[]), ("proof", .str "none")])

def tableOutputJson (o : Options) (command : String) (unit : UnitK) (result : Json) : Json :=
  Json.mkObj (baseFields o command "OK" 0 false true ++ tableFields unit Snapshot.tableProfile ++ [
    ("records", toJson (unit.records.map recordJson)), ("result", result),
    ("diagnostics", .arr #[]), ("proof", .str "none")])

end Pendula.Diagnostics
