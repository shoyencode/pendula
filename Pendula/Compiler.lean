import Pendula.Parser

set_option autoImplicit false

namespace Pendula.Front

private abbrev Check := Except Issue

private structure Context where
  src : Source
  known : Program
  records : List RecordDecl
  tables : List TableDecl
  output : Ty
  constant : Bool
  locals : List (String × Ty) := []
  contract : Bool := false

private def qualify (src : Source) (t : Token) (name : String) : Check String := do
  if let [owner, _] := name.splitOn "::" then
    unless owner == src.name.text || src.imports.any (·.text == owner) do
      throw (t.issue "IMPORT_REQUIRED" owner)
    return name
  return src.name.text ++ "::" ++ name

private def Context.resolve (ctx : Context) (t : Token) (name : String) : Check (Decl Ty) := do
  let full ← qualify ctx.src t name
  let some d := ctx.known.find? (·.name.text == full)
    | throw (t.issue "UNKNOWN_NAME" s!"{full} absent ou non encore défini")
  return d

private def resolveRecord (src : Source) (records : List RecordDecl) (t : Token)
    (name : String) : Check RecordDecl := do
  let full ← qualify src t name
  let some r := records.find? (·.name.text == full)
    | throw (t.issue "UNKNOWN_RECORD" s!"{full} absent ou non encore défini")
  return r

private def resolveType (src : Source) (records : List RecordDecl) (tables : List TableDecl)
    (allowTable : Bool) (t : Token)
    (ty : Ty) : Check Ty := do
  match ty with
  | .i32 | .bool | .vector => return ty
  | .record name _ =>
    let full ← qualify src t name
    if let some table := tables.find? (·.name.text == full) then
      unless allowTable do throw (t.issue "TABLE_PLACEMENT" full)
      return table.ty
    if let some record := records.find? (·.name.text == full) then return record.ty
    if src.tables.any (fun d => src.name.text ++ "::" ++ d.name.text == full) then
      throw (t.issue "TABLE_PLACEMENT" full)
    return (← resolveRecord src records t name).ty
  | .table name .. => throw (t.issue "TABLE_PLACEMENT" name)
  | _ => throw (t.issue "TYPE" "I32, Bool ou enregistrement attendu")

private def lowerRecord (src : Source) (records : List RecordDecl) (tables : List TableDecl)
    (r : RecordDecl) :
    Check RecordDecl := do
  let full := src.name.text ++ "::" ++ r.name.text
  if records.any (·.name.text == full) then throw (r.name.issue "DUPLICATE" full)
  if r.fields.isEmpty then throw (r.name.issue "EMPTY_RECORD" full)
  let mut fields : Array (Token × Ty) := #[]
  let mut nodes := 1
  for (label, raw) in r.fields do
    if fields.any (·.1.text == label.text) then throw (label.issue "DUPLICATE_FIELD" label.text)
    let ty ← resolveType src records tables false label raw
    nodes := nodes + ty.nodes
    if nodes > maxRecordNodes then throw (label.issue "RECORD_LIMIT" full)
    fields := fields.push (label, ty)
  return ⟨{ r.name with text := full }, fields.toList⟩

private def lowerTable (src : Source) (records : List RecordDecl) (tables : List TableDecl)
    (d : TableDecl) : Check TableDecl := do
  let full := src.name.text ++ "::" ++ d.name.text
  if records.any (·.name.text == full) || tables.any (·.name.text == full) ||
      src.name.text == d.name.text || src.imports.any (·.text == d.name.text) then
    throw (d.name.issue "DUPLICATE" full)
  unless d.capacity == TableLayout.capacity do
    throw (d.name.issue "TABLE_CAPACITY" (toString d.capacity))
  let payload ← (resolveRecord src records d.payload d.payload.text).mapError fun e =>
    {e with tag := if e.tag == "UNKNOWN_RECORD" then "TABLE_PAYLOAD" else e.tag}
  unless payload.fields.map (fun (label, ty) => (label.text, ty)) ==
      [("quantite", .i32), ("titulaire", .i32)] do
    throw (d.payload.issue "TABLE_PAYLOAD" payload.name.text)
  return {
    d with
    name := {d.name with text := full}
    payload := {d.payload with text := payload.name.text} }

private def Context.addLocal (ctx : Context) (id : Token) (ty : Ty) : Check Context := do
  if ctx.locals.any (·.1 == id.text) || ctx.src.decls.any (·.name.text == id.text) ||
      ctx.src.records.any (·.name.text == id.text) ||
      ctx.src.tables.any (·.name.text == id.text) ||
      ctx.src.imports.any (·.text == id.text) || ctx.src.name.text == id.text then
    throw (id.issue "SHADOW" id.text)
  return { ctx with locals := (id.text, ty) :: ctx.locals }

private def requireType (e : K) (expected : Ty) : Check Unit := do
  if e.ty != expected then
    throw (Issue.mismatch "TYPE" (toString expected) (toString e.ty) (some e.loc))

private def numeric (e : K) : Check Unit := do
  unless e.ty == .i32 || e.ty == .math do
    throw (e.loc.issue "TYPE" "valeur numérique attendue")

private partial def lower (ctx : Context) (raw : Raw) : Check K := do
  let .node t _ op args := raw
  let build := fun ty children => Tree.node t ty op children
  if let some arity := op.tableArity then
    if ctx.constant then throw (t.issue "TABLE_PLACEMENT" op.render)
    if args.length != arity then
      throw (Issue.mismatch "ARITY" (toString arity) (toString args.length) (some t))
    if let .tableEmpty name := op then
      let full ← qualify ctx.src t name
      let some d := ctx.tables.find? (·.name.text == full)
        | throw (t.issue "UNKNOWN_NAME" full)
      return .node t d.ty (.tableEmpty full) []
    let values ← args.mapM (lower ctx)
    let table :: operands := values | throw (t.issue "INTERNAL" op.render)
    let .table _ _ payload := table.ty
      | throw (Issue.mismatch "TYPE" "table" table.ty.render (some table.loc))
    for v in operands do requireType v .i32
    match op with
    | .tableGet =>
      let some r := ctx.records.find? (·.name.text == payload)
        | throw (t.issue "INTERNAL" payload)
      return build (.outcome r.ty ["Absent"]) values
    | .tableInsert => return build (.outcome table.ty ["Doublon", "Pleine"]) values
    | .tableRemove => return build (.outcome table.ty ["Absent"]) values
    | _ => throw (t.issue "INTERNAL" op.render)
  match op, args with
  | .number _, [] => return build .i32 []
  | .boolean _, [] => return build .bool []
  | .ref name, [] =>
    if let some ty := ctx.locals.lookup name then return build ty []
    if name == "result" then throw (t.issue "RESULT_SCOPE" "result hors postcondition")
    let d ← ctx.resolve t name
    unless d.constant do throw (t.issue "CALL_REQUIRED" name)
    return .node t d.output (.ref d.name.text) []
  | .call name, actuals =>
    if ctx.contract || ctx.constant then
      throw (t.issue "CALL_SCOPE" "appel interdit dans une clause ou une constante")
    let d ← ctx.resolve t name
    if d.constant then throw (t.issue "NOT_CALLABLE" name)
    if actuals.length != d.params.length then
      throw (Issue.mismatch "ARITY" (toString d.params.length) (toString actuals.length) (some t))
    let values ← actuals.mapM (lower ctx)
    for v in values, (_, ty) in d.params do requireType v ty
    return .node t d.output (.call d.name.text) values
  | .record name labels, children =>
    let r ← resolveRecord ctx.src ctx.records t name
    if labels.length != children.length then throw (t.issue "INTERNAL" "champs mal formés")
    let mut seen := #[]
    let mut values := #[]
    for label in labels, child in children do
      if seen.contains label.text then throw (label.issue "DUPLICATE_FIELD" label.text)
      let some (_, ty) := r.fields.find? (·.1.text == label.text)
        | throw (label.issue "UNKNOWN_FIELD" label.text)
      let value ← lower ctx child
      requireType value ty
      seen := seen.push label.text
      values := values.push value
    for (label, _) in r.fields do
      unless seen.contains label.text do throw (t.issue "MISSING_FIELD" label.text)
    return .node t r.ty (.record r.name.text labels) values.toList
  | .field name, [arg] =>
    let x ← lower ctx arg
    let .record _ fields := x.ty | throw (t.issue "NOT_RECORD" (toString x.ty))
    let some ty := fields.lookup name | throw (t.issue "UNKNOWN_FIELD" name)
    return build ty [x]
  | .negate, [arg] =>
    let x ← lower ctx arg
    requireType x .bool
    return build .bool [x]
  | .widen, [arg] =>
    unless ctx.contract do throw (t.issue "LOGIC_ONLY" "as_int réservé aux contrats")
    let x ← lower ctx arg
    requireType x .i32
    return build .math [x]
  | .binary symbol, [a,b] =>
    let x ← lower ctx a
    let y ← lower ctx b
    requireType y x.ty
    if (symbol == "=" || symbol == "!=") && x.ty.hasVector then
      throw (t.issue "VECTOR_SCOPE" "égalité vectorielle non prise en charge")
    if ["and", "or", "implies"].contains symbol then requireType x .bool
    else if symbol != "=" && symbol != "!=" then numeric x
    let ty := if symbol == "+" || symbol == "-" then x.ty else Ty.bool
    return build ty [x,y]
  | .branch, [guard, yes, no] =>
    let g ← lower ctx guard
    requireType g .bool
    let y ← lower ctx yes
    let n ← lower ctx no
    requireType n y.ty
    return build y.ty [g,y,n]
  | .bind _, [value, body] =>
    let v ← lower ctx value
    let b ← lower (← ctx.addLocal t v.ty) body
    return build b.ty [v,b]
  | .iterate index state, [count, initial, step] =>
    if ctx.contract || ctx.constant then
      throw (t.issue "ITERATE_SCOPE" "iterate réservé au corps d'une fonction")
    let n ← lower ctx count
    requireType n .i32
    let v ← lower ctx initial
    let locals ← (← ctx.addLocal index .i32).addLocal state v.ty
    let b ← lower locals step
    requireType b v.ty
    return build v.ty [n, v, b]
  | .vectorLiteral, _ | .vectorLength, _ | .vectorGet, _ | .vectorPush, _ | .vectorSet, _ =>
    if ctx.contract || ctx.constant then
      throw (t.issue "VECTOR_SCOPE" "opération vectorielle réservée au corps d'une fonction")
    let values ← args.mapM (lower ctx)
    let types := values.map Tree.ty
    if op == .vectorLiteral then
      unless values.length ≤ maxVectorItems do throw (t.issue "VECTOR_LIMIT" op.render)
      for value in values do requireType value .i32
      return build .vector values
    let expected := if op == .vectorLength then [.vector]
      else if op == .vectorSet then [.vector, .i32, .i32] else [.vector, .i32]
    unless types.length == expected.length do
      throw (Issue.mismatch "ARITY" (toString expected.length) (toString types.length) (some t))
    for value in values, ty in expected do requireType value ty
    return build (if op == .vectorPush || op == .vectorSet then .vector else .i32) values
  | .success, [arg] =>
    let .outcome payload _ := ctx.output
      | throw (t.issue "RESULT_TYPE" "ok exige un retour Result")
    let x ← lower ctx arg
    requireType x payload
    return build ctx.output [x]
  | .failure reason, [] =>
    let .outcome _ reasons := ctx.output
      | throw (t.issue "RESULT_TYPE" "error exige un retour Result")
    unless reasons.contains reason do throw (t.issue "UNKNOWN_ERROR" reason)
    return build ctx.output []
  | .cases _ errors, subject :: success :: branches =>
    let s ← lower ctx subject
    let .outcome payload reasons := s.ty
      | throw (s.loc.issue "RESULT_TYPE" "case exige une valeur Result")
    for reason in errors do
      unless reasons.contains reason do throw (t.issue "UNKNOWN_ERROR" reason)
    for reason in reasons do
      unless errors.contains reason do throw (t.issue "CASE_MISSING" reason)
    let y ← lower (← ctx.addLocal t payload) success
    let rest ← branches.mapM (lower ctx)
    for r in rest do requireType r y.ty
    return build y.ty (s :: y :: rest)
  | _, _ => throw (t.issue "INTERNAL" "arbre mal formé")

private def lowerDecl (src : Source) (known : Program) (records : List RecordDecl)
    (tables : List TableDecl) (d : Decl Unit) : Check (Decl Ty) := do
  let full := src.name.text ++ "::" ++ d.name.text
  if known.any (·.name.text == full) || records.any (·.name.text == full) ||
      tables.any (·.name.text == full) then
    throw (d.name.issue "DUPLICATE" full)
  if d.constant && d.output != .i32 && d.output != .bool then
    if let .record name _ := d.output then
      if let .ok qualified := qualify src d.name name then
        if tables.any (·.name.text == qualified) then
          throw (d.name.issue "TABLE_PLACEMENT" qualified)
    throw (Issue.mismatch "TYPE" "I32 | Bool" d.output.render (some d.name))
  let output ← match d.output with
    | .outcome payload errors => do
      pure (Ty.outcome (← resolveType src records tables true d.name payload) errors)
    | ty => resolveType src records tables true d.name ty
  let mut ctx : Context := { src, known, records, tables, output, constant := d.constant }
  let mut params := #[]
  for (id, raw) in d.params do
    let ty ← resolveType src records tables true id raw
    ctx ← ctx.addLocal id ty
    params := params.push (id, ty)
  let mut clauses := #[]
  for c in d.clauses do
    let locals := if c.pre then ctx.locals else ("result", output) :: ctx.locals
    let annotate := fun (e : Issue) => {e with owner := some full, clause := some c.label}
    let e ← (lower { ctx with contract := true, locals } c.expr).mapError annotate
    (requireType e .bool).mapError annotate
    clauses := clauses.push (Clause.mk c.label c.pre e)
  let body ← lower ctx d.body
  requireType body output
  return ⟨{ d.name with text := full }, d.constant, params.toList, output, clauses.toList, body⟩

-- Imports only refer to explicitly supplied modules, never files discovered on disk.
def orderSources (sources : List Source) : Check (List Source) := do
  if sources.isEmpty then throw {tag := "NO_SOURCE", detail := "aucune unité"}
  let mut names := #[]
  for src in sources do
    let name := src.name.text.toLower
    if names.contains name then throw (src.name.issue "DUPLICATE_MODULE" src.name.text)
    names := names.push name
    let mut seen := #[]
    for dep in src.imports do
      if seen.contains dep.text then throw (dep.issue "DUPLICATE_IMPORT" dep.text)
      unless sources.any (·.name.text == dep.text) do throw (dep.issue "MISSING_MODULE" dep.text)
      seen := seen.push dep.text
  let mut pending := sources.mergeSort (fun a b => a.name.text <= b.name.text)
  let mut done : List String := []
  let mut ordered := []
  for _ in sources do
    let some src := pending.find? (fun s => s.imports.all (fun i => done.contains i.text))
      | do
        let s :: _ := pending | throw {tag := "INTERNAL", detail := "liste de modules vide"}
        throw (s.name.issue "IMPORT_CYCLE" "dépendance cyclique entre modules")
    ordered := src :: ordered
    done := src.name.text :: done
    pending := pending.filter (·.name.text != src.name.text)
  return ordered.reverse

def compileLibrary (sources : List Source) : Check (Program × List RecordDecl × List TableDecl) := do
  let mut program : Program := []
  let mut records := []
  let mut tables := []
  for src in ← orderSources sources do
    for r in src.records do
      let result := (lowerRecord src records tables r).mapError fun e =>
        {e with owner := some (src.name.text ++ "::" ++ r.name.text)}
      records := (← result) :: records
    for t in src.tables do
      let result := (lowerTable src records tables t).mapError fun e =>
        {e with owner := some (src.name.text ++ "::" ++ t.name.text)}
      tables := (← result) :: tables
    for d in src.decls do
      let result := (lowerDecl src program records tables d).mapError fun e =>
        {e with owner := some (src.name.text ++ "::" ++ d.name.text)}
      program := (← result) :: program
  return (program.reverse, records.reverse, tables.reverse)

def compileWithRecords (sources : List Source) : Check (Program × List RecordDecl) := do
  let (program, records, _) ← compileLibrary sources
  return (program, records)

def compile (sources : List Source) : Check Program := do
  return (← compileWithRecords sources).1

end Pendula.Front
