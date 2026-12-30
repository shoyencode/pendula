import Pendula.Core

set_option autoImplicit false

namespace Pendula.Front

private def isStart (c : Char) := c.isAlpha || c == '_'
private def isPart (c : Char) := isStart c || c.isDigit

-- What `text.replace "\r\n" "\n"` does, without the string searcher of the core
-- library, part of which is opaque.
def joinCrlf : List Char → List Char
  | '\r' :: '\n' :: rest => '\n' :: joinCrlf rest
  | c :: rest => c :: joinCrlf rest
  | [] => []

private def isControl (c : Char) : Bool :=
  c == '\r' || c == '\x00' || (0x202a ≤ c.toNat && c.toNat ≤ 0x202e) ||
    (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069) || [0x061c, 0x200e, 0x200f].contains c.toNat

-- One step consumes at least one character: that is why the recursion ends.
private def scan (file : String) (chars : List Char) (tokens : Array Token) (line column : Nat)
    (comment : Option Token) : Except Issue (List Token) :=
  match chars with
  | [] =>
    match comment with
    | some t => throw (t.issue "LEX_COMMENT" "commentaire non terminé")
    | none => pure (tokens.push ⟨file, line, column, "<fin>"⟩).toList
  | c :: rest =>
    let next := rest.head?.getD '\x00'
    let pair := String.ofList [c, next]
    let t : Token := ⟨file, line, column, toString c⟩
    if isControl c then
      throw (t.issue "LEX_CONTROL" "caractère de contrôle interdit")
    else if c == '\n' then
      scan file rest tokens (line + 1) 1 comment
    else if comment.isSome then
      if pair == "*/" then scan file rest.tail tokens line (column + 2) none
      else if pair == "/*" then
        throw (t.issue "LEX_COMMENT" "commentaire imbriqué interdit")
      else scan file rest tokens line (column + 1) comment
    else if pair == "/*" then
      scan file rest.tail tokens line (column + 2) (some t)
    else if c == ' ' || c == '\t' then
      scan file rest tokens line (column + 1) comment
    else if isStart c || c.isDigit then
      let more := rest.takeWhile isPart
      scan file (rest.dropWhile isPart) (tokens.push { t with text := String.ofList (c :: more) })
        line (column + 1 + more.length) comment
    else if ["::", "->", "=>", "<=", ">=", "!="].contains pair then
      scan file rest.tail (tokens.push { t with text := pair }) line (column + 2) comment
    else if "(){}[];:,.=<>+-".toList.contains c then
      scan file rest (tokens.push t) line (column + 1) comment
    else throw (t.issue "LEX_CHAR" s!"caractère inattendu : {c}")
termination_by chars.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_tail]
  all_goals first
    | omega
    | exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

private def lex (file text : String) : Except Issue (List Token) :=
  scan file (joinCrlf text.toList) #[] 1 1 none

private abbrev P := StateT (List Token) (Except Issue)

private def failAt {α : Type} (t : Token) (msg : String) : P α :=
  throw (t.issue "SYNTAX" msg)

private def peek : P Token := do
  let t :: _ ← get | throw {tag := "SYNTAX", detail := "fin inattendue"}
  return t

private def takeToken : P Token := do
  let t ← peek
  modify List.tail
  return t

private def accept (s : String) : P Bool := do
  if (← peek).text != s then return false
  discard takeToken
  return true

private def expect (s : String) : P Unit := do
  let t ← takeToken
  unless t.text == s do throw (Issue.mismatch "SYNTAX" s t.text (some t))

private def reserved := ["module", "import", "const", "fn", "I32", "Bool", "Result",
  "requires", "ensures", "result", "bind", "case", "if", "then", "else", "ok", "error",
  "and", "or", "not", "implies", "true", "false", "as_int"]

private def ident : P Token := do
  let t ← takeToken
  unless t.text.toList.head?.any isStart && !reserved.contains t.text do
    failAt t s!"identifiant attendu, trouvé « {t.text} »"
  return t

private def qualifiedIdent : P String := do
  let id ← ident
  if ← accept "::" then return id.text ++ "::" ++ (← ident).text
  return id.text

private def valueType : P Ty := do
  if ← accept "I32" then return .i32
  if ← accept "Bool" then return .bool
  let name ← qualifiedIdent
  if name == "Vec" then
    if ← accept "[" then
      expect "I32"
      expect "]"
      return .vector
  return .record name []

-- The loops below take the number of tokens left as their bound. Every turn takes
-- at least one token, so the bound is never what ends them.
private def outOfTokens {α : Type} : P α :=
  throw {tag := "SYNTAX", detail := "fin inattendue"}

private def fieldsLoop {α : Type} (readField : Token → P α) :
    Nat → Array (Token × α) → P (List (Token × α))
  | 0, _ => outOfTokens
  | turns + 1, entries => do
    let label ← ident
    expect ":"
    let entries := entries.push (label, ← readField label)
    if ← accept "}" then return entries.toList
    expect ","
    fieldsLoop readField turns entries

private def fields {α : Type} (readField : Token → P α) : P (List (Token × α)) := do
  expect "{"
  if ← accept "}" then return []
  fieldsLoop readField (← get).length #[]

private def number : P Int := do
  let t ← peek
  let neg ← accept "-"
  let digits ← takeToken
  let some n := digits.text.toNat? | failAt digits "entier décimal attendu"
  let v : Int := if neg then -Int.ofNat n else Int.ofNat n
  unless fitsI32 v do failAt t "littéral hors de I32"
  return v

private def outputType : P Ty := do
  unless ← accept "Result" do return ← valueType
  expect "<"
  let ty ← valueType
  let mut errors := #[]
  repeat
    expect ","
    let e ← ident
    if errors.contains e.text then failAt e "motif d'erreur dupliqué"
    errors := errors.push e.text
    if ← accept ">" then break
  return .outcome ty errors.toList

private def node (t : Token) (op : Op) (children : List Raw := []) : Raw :=
  .node t () op children

private def precedence (s : String) : Nat :=
  if ["and", "or", "implies"].contains s then 1
  else if ["=", "!=", "<", ">", "<=", ">="].contains s then 2
  else if s == "+" || s == "-" then 3
  else 0

mutual
private partial def expr (minPrec : Nat := 1) : P Raw := do
  let mut lhs ← projected
  let mut previous := ""
  repeat
    let op ← peek
    let prec := precedence op.text
    if prec < minPrec then break
    if prec == 2 && precedence previous == 2 then failAt op "comparaison chaînée interdite"
    if prec == 1 && precedence previous == 1 && (previous != op.text || previous == "implies") then
      failAt op "parenthèses requises entre ces connecteurs"
    discard takeToken
    let rhs ← expr (prec + 1)
    lhs := node op (.binary op.text) [lhs, rhs]
    previous := op.text
  return lhs

private partial def projected : P Raw := do
  let mut value ← atom
  while ← accept "." do
    let label ← ident
    value := node label (.field label.text) [value]
  return value

private partial def atom : P Raw := do
  let t ← peek
  if ← accept "(" then
    let inner ← expr
    expect ")"
    return inner
  if ← accept "if" then
    let cond ← expr
    expect "then"
    let yes ← expr
    expect "else"
    return node t .branch [cond, yes, ← expr]
  if ← accept "bind" then
    let name ← ident
    expect "="
    let value ← expr
    expect ";"
    return node name (.bind name.text) [value, ← expr]
  if ← accept "case" then
    let subject ← expr
    expect "{"
    expect "ok"
    expect "("
    expect "bind"
    let name ← ident
    expect ")"
    expect "=>"
    let success ← expr
    expect ";"
    let mut errors := #[]
    let mut branches := #[]
    while ← accept "error" do
      expect "("
      let e ← ident
      if errors.contains e.text then failAt e "branche d'erreur dupliquée"
      expect ")"
      expect "=>"
      errors := errors.push e.text
      branches := branches.push (← expr)
      expect ";"
    expect "}"
    return node name (.cases name.text errors.toList) (subject :: success :: branches.toList)
  if ← accept "not" then return node t .negate [← projected]
  if ← accept "result" then return node t (.ref "result")
  if ← accept "true" then return node t (.boolean true)
  if ← accept "false" then return node t (.boolean false)
  if t.text == "ok" || t.text == "as_int" || t.text == "error" then
    discard takeToken
    expect "("
    if t.text == "error" then
      let e ← ident
      expect ")"
      return node t (.failure e.text)
    let arg ← expr
    expect ")"
    return node t (if t.text == "ok" then .success else .widen) [arg]
  if t.text == "-" || t.text.toList.head?.any Char.isDigit then
    return node t (.number (← number))
  let name ← qualifiedIdent
  let vectorOp := [("vec", Op.vectorLiteral), ("vec_length", .vectorLength),
    ("vec_get", .vectorGet), ("vec_push", .vectorPush), ("vec_set", .vectorSet)].lookup name
  if let some op := vectorOp then
    if ← accept "[" then
      let mut args := #[]
      unless ← accept "]" do
        repeat
          if args.size >= maxVectorItems then throw (t.issue "VECTOR_LIMIT" name)
          args := args.push (← expr)
          if ← accept "]" then break
          expect ","
      return node t op args.toList
  if name == "iterate" then
    if ← accept "[" then
      let count ← expr
      expect ","
      let initial ← expr
      expect ","
      let index ← ident
      expect ","
      let state ← ident
      expect ","
      let step ← expr
      expect "]"
      return node t (.iterate index state) [count, initial, step]
  if name == "table_empty" then
    if ← accept "[" then
      let table ← qualifiedIdent
      expect "]"
      return node t (.tableEmpty table)
  let tableOp := [("table_get", Op.tableGet), ("table_insert", Op.tableInsert),
    ("table_remove", Op.tableRemove)].lookup name
  if let some op := tableOp then
    if ← accept "[" then
      let mut args := #[]
      unless ← accept "]" do
        repeat
          args := args.push (← expr)
          if ← accept "]" then break
          expect ","
      return node t op args.toList
  -- The reserved token `ok` opens the arms in `case x { ok ... }`, never a field.
  if let brace :: next :: _ ← get then
    if brace.text == "{" && next.text != "ok" then
      let (labels, children) := (← fields fun _ => expr).unzip
      return node t (.record name labels) children
  unless ← accept "(" do return node t (.ref name)
  let mut args := #[]
  unless ← accept ")" do
    repeat
      args := args.push (← expr)
      if ← accept ")" then break
      expect ","
  return node t (.call name) args.toList
end

private def declaration : P (Decl Unit) := do
  if ← accept "const" then
    let name ← ident
    expect ":"
    let ty ← valueType
    expect "="
    let value ← expr
    expect ";"
    return ⟨name, true, [], ty, [], value⟩
  expect "fn"
  let name ← ident
  expect "("
  let mut params := #[]
  unless ← accept ")" do
    repeat
      let p ← ident
      expect ":"
      params := params.push (p, ← valueType)
      if ← accept ")" then break
      expect ","
  expect "->"
  let output ← outputType
  let mut clauses : Array (Clause Unit) := #[]
  while ["requires", "ensures"].contains (← peek).text do
    let kind ← takeToken
    let label ← ident
    if clauses.any (fun c => c.label.text == label.text) then failAt label "clause dupliquée"
    expect ":"
    clauses := clauses.push ⟨label, kind.text == "requires", ← expr⟩
    expect ";"
  expect "{"
  let body ← expr
  expect "}"
  return ⟨name, false, params.toList, output, clauses.toList, body⟩

private def unitParser : P Source := do
  expect "module"
  let name ← ident
  expect ";"
  let mut imports := #[]
  while ← accept "import" do
    imports := imports.push (← ident)
    expect ";"
  let mut records := #[]
  while ← accept "record" do
    let id ← ident
    records := records.push (RecordDecl.mk id (← fields fun _ => valueType))
  let mut tables := #[]
  while ← accept "table" do
    let id ← ident
    expect "["
    let capacity ← takeToken
    let next ← peek
    unless capacity.text == "2" && next.text == "]" do
      throw (Issue.mismatch "TABLE_CAPACITY" "2"
        (if capacity.text == "2" then next.text else capacity.text)
        (some (if capacity.text == "2" then next else capacity)))
    expect "]"
    expect "of"
    let payload ← peek
    let name ← try qualifiedIdent catch e =>
      throw {e with tag := "TABLE_PAYLOAD"}
    expect ";"
    tables := tables.push (TableDecl.mk id TableLayout.capacity {payload with text := name})
  let mut decls := #[]
  while (← peek).text != "<fin>" do
    let next ← peek
    if next.text == "table" then throw (next.issue "TABLE_PLACEMENT" next.text)
    decls := decls.push (← declaration)
  if decls.isEmpty && records.isEmpty && tables.isEmpty then failAt name "module vide"
  return {
    name, imports := imports.toList, decls := decls.toList, records := records.toList
    tables := tables.toList }

def parseSource (file text : String) : Except Issue Source := do
  let (src, _) ← unitParser.run (← lex file text)
  return src

private def vectorItems (t : Token) : Nat → Array Int → P (Array Int)
  | 0, _ => outOfTokens
  | turns + 1, items => do
    if items.size >= maxVectorItems then throw (t.issue "VECTOR_LIMIT" "Vec[I32]")
    let items := items.push (← number)
    if ← accept "]" then return items
    expect ","
    vectorItems t turns items

private def tableItems (name : String) (capacity : Nat) :
    Nat → Array TableEntry → P (Array TableEntry)
  | 0, _ => outOfTokens
  | turns + 1, entries => do
    let loc ← peek
    let key ← number
    if entries.any (·.key == key) || entries.size >= capacity then failAt loc name
    expect ":"
    expect "("
    let quantite ← number
    expect ","
    let titulaire ← number
    expect ")"
    let entries := entries.push ⟨key, quantite, titulaire⟩
    if ← accept "]" then return entries
    expect ","
    tableItems name capacity turns entries

private theorem sizeOf_lookup {layout : List (String × Ty)} {label : String} {ty : Ty}
    (found : layout.lookup label = some ty) : sizeOf ty < sizeOf layout := by
  induction layout with
  | nil => simp at found
  | cons head rest ih =>
    obtain ⟨name, first⟩ := head
    simp only [List.lookup_cons] at found
    split at found
    · cases found
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega
    · have := ih found
      simp only [List.cons.sizeOf_spec]
      omega

-- Command-line values follow the expected layout, never the expression grammar.
private def literal (ty : Ty) : P Value := do
  let t ← peek
  match ty with
  | .i32 => return .num (← number)
  | .bool =>
    if ← accept "true" then return .truth true
    expect "false"
    return .truth false
  | .vector =>
    expect "vec"
    expect "["
    if ← accept "]" then return .vector #[]
    return .vector (← vectorItems t (← get).length #[])
  | .record name layout =>
    let id ← qualifiedIdent
    unless id == name || (name.splitOn "::").getLast? == some id do failAt t name
    let entries ← fields fun label => do
      match _found : layout.lookup label.text with
      | none => failAt label label.text
      | some fieldTy => literal fieldTy
    let (labels, values) := entries.unzip
    let some ordered := orderedFields layout labels values | failAt t name
    return .record name ordered
  | .table name capacity _ =>
    let id ← qualifiedIdent
    unless id == name do failAt t name
    expect "["
    let entries ← if ← accept "]" then pure #[] else tableItems name capacity (← get).length #[]
    let sorted := entries.toList.mergeSort (fun a b => a.key ≤ b.key)
    unless TableEntry.valid capacity sorted do failAt t name
    return .table name sorted
  | _ => failAt t "type d'argument invalide"
termination_by sizeOf ty
decreasing_by
  have := sizeOf_lookup _found
  simp only [Ty.record.sizeOf_spec]
  omega

private def parseArgument (ty : Ty) (text : String) : Except Issue Value := do
  if let .table .. := ty then
    unless (text.splitOn "/*").length == 1 do
      throw {tag := "TABLE_LITERAL", detail := text}
  let (value, rest) ← (literal ty).run (← lex "<argument>" text)
  let _ ← (expect "<fin>").run rest
  return value

def parseLiteral (ty : Ty) (text : String) : Except Issue Value :=
  let parsed := parseArgument ty text
  match ty with
  | .table .. => parsed.mapError fun e =>
    Issue.mismatch "TABLE_LITERAL" ty.render text e.location
  | _ => parsed

end Pendula.Front
