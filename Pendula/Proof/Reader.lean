import Pendula.Snapshot

set_option autoImplicit false

namespace Pendula.Proof.Reader

open Pendula.Front

-- Check a proposed typing derivation against the parsed source, without
-- calling the producer's name resolver or type inference.
private structure Scope where
  src : Source
  previous : Program
  records : List RecordDecl
  tables : List TableDecl
  locals : List (String × Ty)
  output : Ty
  calls : Bool
  logic : Bool
  constant : Bool

private abbrev Read := Except String

private def ensureAt (t : Token) (ok : Bool) : Read Unit := do
  unless ok do throw (t.message "READER_MISMATCH" t.text)

private def extend (s : Scope) (id : Token) (ty : Ty) : Read Scope := do
  ensureAt id (!s.previous.any (·.name.text == id.text) && !(s.locals.lookup id.text).isSome &&
    id.text != s.src.name.text &&
    !s.src.decls.any (·.name.text == id.text) && !s.src.records.any (·.name.text == id.text) &&
    !s.src.tables.any (·.name.text == id.text) &&
    !s.src.imports.any (·.text == id.text))
  return {s with locals := (id.text, ty) :: s.locals}

private def nominal (src : Source) (t : Token) (name : String) : Read String := do
  match name.splitOn "::" with
  | [_] => pure (src.name.text ++ "::" ++ name)
  | [owner, _] =>
    ensureAt t (owner == src.name.text || src.imports.any (·.text == owner))
    pure name
  | _ => throw (t.message "READER_TYPE" name)

-- Recover the layout from earlier declarations, never from the proposed tree.
private def dataType (src : Source) (known : List RecordDecl) (t : Token) (raw : Ty)
    (tables : List TableDecl := []) : Read Ty := do
  match raw with
  | .i32 | .bool => return raw
  | .vector => throw (t.message "READER_VECTOR_UNSUPPORTED" "vecteur expérimental")
  | .record name [] =>
    let full ← nominal src t name
    if let some decl := known.find? (·.name.text == full) then return decl.ty
    if let some decl := tables.find? (·.name.text == full) then return decl.ty
    throw (t.message "READER_TYPE" full)
  | _ => throw (t.message "READER_TYPE" raw.render)

private def readFields (src : Source) (known : List RecordDecl) (raw : RecordDecl) :
    Read RecordDecl := do
  let full := src.name.text ++ "::" ++ raw.name.text
  let names := raw.fields.map (·.1.text)
  ensureAt raw.name (!raw.fields.isEmpty && names.eraseDups == names &&
    !known.any (·.name.text == full) && !src.decls.any (·.name.text == raw.name.text) &&
    !src.tables.any (·.name.text == raw.name.text))
  let fields ← raw.fields.mapM fun (label, ty) => do
    return (label, ← dataType src known label ty)
  let decl : RecordDecl := ⟨{raw.name with text := full}, fields⟩
  ensureAt raw.name (decl.ty.nodes ≤ maxRecordNodes)
  return decl

private def readTable (src : Source) (records : List RecordDecl) (known : List TableDecl)
    (raw : TableDecl) : Read TableDecl := do
  let name := raw.name.text
  let full := src.name.text ++ "::" ++ name
  let payload ← nominal src raw.payload raw.payload.text
  let some r := records.find? (·.name.text == payload)
    | throw (raw.payload.message "READER_TYPE" payload)
  ensureAt raw.payload (r.fields.map (fun (t, ty) => (t.text, ty)) ==
    [("quantite", .i32), ("titulaire", .i32)])
  ensureAt raw.name (raw.capacity == TableLayout.capacity && !known.any (·.name.text == full) &&
    !src.records.any (·.name.text == name) && !src.decls.any (·.name.text == name) &&
    !src.imports.any (·.text == name) && name != src.name.text)
  return ⟨{raw.name with text := full}, raw.capacity, {raw.payload with text := payload}⟩

private def global (s : Scope) (t : Token) (raw resolved : String) : Read (Decl Ty) := do
  let [owner, field] := resolved.splitOn "::"
    | throw (t.message "READER_NAME" resolved)
  ensureAt t ((raw == resolved || (owner == s.src.name.text && raw == field)) &&
    (owner == s.src.name.text || s.src.imports.any (·.text == owner)))
  let some d := s.previous.find? (·.name.text == resolved)
    | throw (t.message "READER_NAME" resolved)
  return d

private def term (s : Scope) (raw : Raw) (typed : K) : Read Unit := do
  let .node r _ rawOp children := raw
  let .node t ty op args := typed
  ensureAt r (t == r && children.length == args.length)
  let types := args.map Tree.ty
  match rawOp, op with
  | .iterate .., _ | _, .iterate .. =>
    throw (r.message "READER_ITERATE_UNSUPPORTED" "parcours expérimental")
  | .vectorLiteral, _ | .vectorLength, _ | .vectorGet, _ | .vectorPush, _ | .vectorSet, _
  | _, .vectorLiteral | _, .vectorLength | _, .vectorGet | _, .vectorPush | _, .vectorSet =>
    throw (r.message "READER_VECTOR_UNSUPPORTED" "vecteur expérimental")
  | .tableEmpty x, .tableEmpty y =>
    let name ← nominal s.src r x
    let some table := s.tables.find? (·.name.text == name)
      | throw (r.message "READER_TYPE" name)
    ensureAt r (!s.constant && args.isEmpty && y == name && ty == table.ty)
  | .ref x, .ref y =>
    ensureAt r args.isEmpty
    if let some localTy := s.locals.lookup x then
      ensureAt r (x == y && localTy == ty)
    else
      let d ← global s r x y
      ensureAt r (d.constant && d.output == ty)
  | .call x, .call y =>
    let d ← global s r x y
    ensureAt r (s.calls && !d.constant && d.output == ty && types == d.params.map (·.2))
  | .record x labels, .record y actual =>
    let expected ← dataType s.src s.records r (.record x [])
    let .record name layout := expected | throw (r.message "READER_TYPE" x)
    ensureAt r (ty == expected && name == y && labels == actual &&
      labels.length == args.length && labels.length == layout.length)
    let mut seen := []
    for label in labels, fieldTy in types do
      ensureAt label (!seen.contains label.text && layout.lookup label.text == some fieldTy)
      seen := label.text :: seen
  | .field x, .field y =>
    let [.record _ layout] := types | throw (r.message "READER_TYPE" x)
    ensureAt r (x == y && x == t.text && layout.lookup x == some ty)
  | _, _ =>
    ensureAt r (rawOp == op)
    match op, args with
    | .tableGet, [table, key] =>
      let .table _ _ payload := table.ty | throw (r.message "READER_TYPE" r.text)
      let some record := s.records.find? (·.name.text == payload)
        | throw (r.message "READER_TYPE" payload)
      ensureAt r (!s.constant && key.ty == .i32 && ty == .outcome record.ty ["Absent"])
    | .tableInsert, [table, key, quantity, holder] =>
      let .table .. := table.ty | throw (r.message "READER_TYPE" r.text)
      ensureAt r (!s.constant && [key.ty, quantity.ty, holder.ty] == [.i32, .i32, .i32] &&
        ty == .outcome table.ty ["Doublon", "Pleine"])
    | .tableRemove, [table, key] =>
      let .table .. := table.ty | throw (r.message "READER_TYPE" r.text)
      ensureAt r (!s.constant && key.ty == .i32 && ty == .outcome table.ty ["Absent"])
    | .number n, [] => ensureAt r (fitsI32 n && ty == .i32)
    | .boolean _, [] => ensureAt r (ty == .bool)
    | .binary symbol, [x,y] =>
      let numeric := x.ty == .i32 || (s.logic && x.ty == .math)
      ensureAt r (x.ty == y.ty)
      match symbol with
      | "+" | "-" => ensureAt r (numeric && ty == x.ty)
      | "<" | ">" | "<=" | ">=" => ensureAt r (numeric && ty == .bool)
      | "=" | "!=" => ensureAt r (ty == .bool)
      | "and" | "or" | "implies" => ensureAt r (x.ty == .bool && ty == .bool)
      | _ => throw (r.message "READER_OPERATOR" symbol)
    | .negate, [x] => ensureAt r (x.ty == .bool && ty == .bool)
    | .widen, [x] => ensureAt r (s.logic && x.ty == .i32 && ty == .math)
    | .branch, _ => ensureAt r (types == [.bool, ty, ty])
    | .success, [x] =>
      let .outcome payload _ := ty | throw (r.message "READER_RESULT" "ok")
      ensureAt r (ty == s.output && x.ty == payload)
    | .failure reason, [] =>
      let .outcome _ errors := ty | throw (r.message "READER_RESULT" reason)
      ensureAt r (ty == s.output && errors.contains reason)
    | .bind name, [x,y] => ensureAt r (name == t.text && y.ty == ty)
    | .cases name errors, x :: _ :: _ =>
      let .outcome _ reasons := x.ty | throw (r.message "READER_RESULT" "case")
      ensureAt r (name == t.text && args.length == errors.length + 2 &&
        errors.mergeSort == reasons.mergeSort && types.tail.all (· == ty))
    | _, _ => throw (r.message "READER_SHAPE" "expression")
  for step : pair in (children.zip args).zipIdx do
    let scope ← match op, types, pair.2 with
      | .bind _, a :: _, 1 | .cases .., .outcome a _ :: _, 1 => extend s t a
      | _, _, _ => pure s
    term scope pair.1.1 pair.1.2
termination_by sizeOf typed
decreasing_by
  have inside := (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp step))).2
  refine Nat.lt_trans (List.sizeOf_lt_of_mem inside) ?_
  simp only [Tree.node.sizeOf_spec]
  omega

def validate (f : Snapshot.Frozen) : Read Unit := do
  let mut rest := f.unit.program
  let mut records : List RecordDecl := []
  let mut tables : List TableDecl := []
  let mut previous : Program := []
  let mut seen := []
  for src in ← (orderSources f.sources).mapError toString do
    for i in src.imports do ensureAt i (seen.contains i.text)
    for raw in src.records do
      let decl ← readFields src records raw
      records := decl :: records
    for raw in src.tables do
      let decl ← readTable src records tables raw
      tables := decl :: tables
    for raw in src.decls do
      let d :: tail := rest | throw (raw.name.message "READER_MISSING" raw.name.text)
      let full := src.name.text ++ "::" ++ raw.name.text
      let params ← raw.params.mapM fun (label, ty) => do
        return (label, ← dataType src records label ty (if raw.constant then [] else tables))
      let output ← match raw.output with
        | .outcome payload errors => do
          ensureAt raw.name (!raw.constant && !errors.isEmpty && errors.eraseDups == errors)
          pure (Ty.outcome (← dataType src records raw.name payload tables) errors)
        | ty => dataType src records raw.name ty (if raw.constant then [] else tables)
      ensureAt raw.name (d.name == {raw.name with text := full} && raw.constant == d.constant &&
        params == d.params && output == d.output && raw.clauses.length == d.clauses.length &&
        (!d.constant || d.output == .i32 || d.output == .bool) &&
        !previous.any (·.name.text == full))
      let mut scope : Scope :=
        {src, previous, records, tables, locals := [], output := d.output,
          calls := !d.constant, logic := false, constant := d.constant}
      for (id, ty) in params do scope ← extend scope id ty
      for c in raw.clauses, k in d.clauses do
        ensureAt c.label (c.label == k.label && c.pre == k.pre && k.expr.ty == .bool)
        let locals := if c.pre then scope.locals else ("result", d.output) :: scope.locals
        term {scope with locals, calls := false, logic := true} c.expr k.expr
      ensureAt d.name (d.body.ty == output)
      term scope raw.body d.body
      previous := d :: previous
      rest := tail
    seen := src.name.text :: seen
  unless rest.isEmpty do throw "READER_EXTRA: déclaration supplémentaire"
  unless records.reverse == f.unit.records do throw "READER_MISMATCH: enregistrements"
  unless tables.reverse == f.unit.tables do throw "READER_MISMATCH: tables"

end Pendula.Proof.Reader
