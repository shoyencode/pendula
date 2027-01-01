import Pendula.Compiler

set_option autoImplicit false

namespace Pendula.Front

mutual
def Value.render : Value → String
  | .num n => toString n
  | .truth b => toString b
  | .vector items => "vec[" ++ String.intercalate "," (items.toList.map toString) ++ "]"
  | .record name fields =>
    name ++ "{" ++ String.intercalate "," (Value.renderFields fields) ++ "}"
  | .table name entries =>
    let items := entries.map fun e => s!"{e.key}:({e.quantite},{e.titulaire})"
    name ++ "[" ++ String.intercalate "," items ++ "]"
  | .success v => "ok(" ++ v.render ++ ")"
  | .failure reason => "error(" ++ reason ++ ")"

def Value.renderFields : List (String × Value) → List String
  | [] => []
  | (k, v) :: rest => (k ++ ":" ++ v.render) :: Value.renderFields rest
end

abbrev Values := List (String × Value)
abbrev EvalM := StateT Nat (Except Issue)

def visit (t : Token) (count : Nat := 1) : EvalM Unit := do
  let fuel ← get
  if fuel < count then throw (t.issue "EVAL_LIMIT" "budget d'évaluation épuisé")
  set (fuel - count)

def equalEntries (t : Token) : List TableEntry → List TableEntry → EvalM Bool
  | [], [] => pure true
  | a :: xs, b :: ys => do
    visit t 2
    if a == b then equalEntries t xs ys else pure false
  | _, _ => visit t *> pure false

def equalValues (t : Token) : Value → Value → EvalM Bool
  | .table a xs, .table b ys =>
    if a == b then equalEntries t xs ys else pure false
  | .success a, .success b => equalValues t a b
  | a, b => pure (a == b)

-- A match on the constructor, without going through the equality of `Ty`.
def _root_.Pendula.Front.Ty.isI32 : Ty → Bool
  | .i32 => true
  | _ => false

def binary (t : Token) (ty : Ty) (op : String) (a b : Value) : EvalM Value := do
  match op, a, b with
  | "=", _, _ => return .truth (← equalValues t a b)
  | "!=", _, _ => return .truth (!(← equalValues t a b))
  | "and", .truth x, .truth y => return .truth (x && y)
  | "or", .truth x, .truth y => return .truth (x || y)
  | "implies", .truth x, .truth y => return .truth (!x || y)
  | "<", .num x, .num y => return .truth (x < y)
  | "<=", .num x, .num y => return .truth (x ≤ y)
  | ">", .num x, .num y => return .truth (x > y)
  | ">=", .num x, .num y => return .truth (x ≥ y)
  | "+", .num x, .num y | "-", .num x, .num y =>
    let n := if op == "+" then x + y else x - y
    if ty.isI32 && !fitsI32 n then throw (t.issue "OVERFLOW" s!"{x} {op} {y}")
    return .num n
  | _, _, _ => throw (t.issue "INTERNAL" s!"opération K invalide : {op}")

structure Runtime where
  program : Program
  constants : Values
  tableProfile : Bool

def findEntry (t : Token) (key : Int) : List TableEntry → EvalM (Option TableEntry)
  | [] => pure none
  | e :: rest => do
    visit t
    if e.key == key then return some e
    if e.key > key then return none
    findEntry t key rest

def insertEntry (t : Token) (entry : TableEntry) (capacity : Nat)
    (entries : List TableEntry) : EvalM (Except String (List TableEntry)) := do
  let mut count := 0
  let mut before : List TableEntry := []
  let mut suffix := entries
  for e in entries do
    visit t
    if entry.key == e.key then return .error "Doublon"
    if e.key < entry.key then
      before := e :: before
      suffix := suffix.tail
    count := count + 1
  if count >= capacity then return .error "Pleine"
  visit t (before.length + 1)
  return .ok (before.reverseAux (entry :: suffix))

def removeEntry (t : Token) (key : Int) :
    List TableEntry → EvalM (Option (List TableEntry))
  | [] => pure none
  | e :: rest => do
    visit t
    if e.key == key then return some rest
    if e.key > key then return none
    let some reduced ← removeEntry t key rest | return none
    visit t
    return some (e :: reduced)

theorem mem_of_lookup_zip {α : Type} {keys : List String} {items : List α} {key : String}
    {item : α} (found : (keys.zip items).lookup key = some item) : item ∈ items := by
  induction keys generalizing items with
  | nil => simp at found
  | cons k ks ih =>
    cases items with
    | nil => simp at found
    | cons x xs =>
      simp only [List.zip_cons_cons, List.lookup_cons] at found
      split at found
      · cases found; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih found)

-- `depth` bounds the nesting of calls, so that Lean accepts the recursion. Every
-- caller passes its fuel as `depth`, and a call spends fuel before it descends,
-- so the bound is never what refuses (`evaluate_depth` in `EvalLemmas`).
mutual
def evaluate (rt : Runtime) (depth : Nat) (locals : Values) : K → EvalM Value
  | .node t ty op args => do
  visit t
  match _shape : op, _args : args with
  | .number n, [] => return .num n
  | .boolean b, [] => return .truth b
  | .tableEmpty name, [] => return .table name []
  | .tableGet, [table, key] =>
    let .table _ entries ← evaluate rt depth locals table | throw (t.issue "INTERNAL" op.render)
    let .num k ← evaluate rt depth locals key | throw (t.issue "INTERNAL" op.render)
    let .outcome (.record payload _) _ := ty | throw (t.issue "INTERNAL" op.render)
    let some e ← findEntry t k entries | return .failure "Absent"
    return .success (.record payload [("quantite", .num e.quantite), ("titulaire", .num e.titulaire)])
  | .tableInsert, [table, key, quantity, holder] =>
    let .table name entries ← evaluate rt depth locals table | throw (t.issue "INTERNAL" op.render)
    let .num k ← evaluate rt depth locals key | throw (t.issue "INTERNAL" op.render)
    let .num q ← evaluate rt depth locals quantity | throw (t.issue "INTERNAL" op.render)
    let .num h ← evaluate rt depth locals holder | throw (t.issue "INTERNAL" op.render)
    let .table _ capacity _ := table.ty | throw (t.issue "INTERNAL" op.render)
    match ← insertEntry t ⟨k, q, h⟩ capacity entries with
    | .ok updated => return .success (.table name updated)
    | .error reason => return .failure reason
  | .tableRemove, [table, key] =>
    let .table name entries ← evaluate rt depth locals table | throw (t.issue "INTERNAL" op.render)
    let .num k ← evaluate rt depth locals key | throw (t.issue "INTERNAL" op.render)
    let some updated ← removeEntry t k entries | return .failure "Absent"
    return .success (.table name updated)
  | .ref name, [] =>
    let some v := locals.lookup name <|> rt.constants.lookup name
      | throw (t.issue "INTERNAL" s!"valeur absente : {name}")
    return v
  | .call name, actuals =>
    let some d := rt.program.find? (·.name.text == name)
      | throw (t.issue "INTERNAL" s!"fonction absente : {name}")
    let values ← actuals.attach.mapM fun ⟨x, _⟩ => evaluate rt depth locals x
    match depth with
    | 0 => throw (t.issue "EVAL_LIMIT" "budget d'évaluation épuisé")
    | below + 1 => invoke rt below t d values
  | .record name labels, children =>
    let .record _ layout := ty | throw (t.issue "INTERNAL" "type d'enregistrement attendu")
    let some fields := orderedFields layout labels (← children.attach.mapM fun ⟨x, _⟩ => evaluate rt depth locals x)
      | throw (t.issue "INTERNAL" "champs d'enregistrement invalides")
    return .record name fields
  | .field name, [arg] =>
    let .record _ fields ← evaluate rt depth locals arg | throw (t.issue "INTERNAL" "enregistrement attendu")
    let some v := fields.lookup name | throw (t.issue "INTERNAL" s!"champ absent : {name}")
    return v
  | .binary symbol, [a, b] =>
    let left ← evaluate rt depth locals a
    if symbol == "implies" && left == .truth false then return .truth true
    binary t ty symbol left (← evaluate rt depth locals b)
  | .negate, [x] =>
    let .truth b ← evaluate rt depth locals x | throw (t.issue "INTERNAL" "Bool attendu")
    return .truth (!b)
  | .widen, [x] => evaluate rt depth locals x
  | .branch, [guard, yes, no] =>
    let .truth b ← evaluate rt depth locals guard | throw (t.issue "INTERNAL" "garde non booléenne")
    if b then evaluate rt depth locals yes else evaluate rt depth locals no
  | .bind name, [value, body] => evaluate rt depth ((name, ← evaluate rt depth locals value) :: locals) body
  | .iterate index state, [count, initial, step] =>
    let .num n ← evaluate rt depth locals count | throw (t.issue "INTERNAL" "itération non entière")
    if n < 0 then throw (t.issue "ITERATE_COUNT" "nombre d'itérations négatif")
    let mut value ← evaluate rt depth locals initial
    for i in [:n.toNat] do
      visit t
      value ← evaluate rt depth ((index.text, .num (Int.ofNat i)) :: (state.text, value) :: locals) step
    return value
  | .vectorLiteral, _ => do
    if args.length > maxVectorItems then throw (t.issue "VECTOR_LIMIT" "Vec[I32]")
    let mut items := #[]
    for arg in args do
      let .num x ← evaluate rt depth locals arg | throw (t.issue "INTERNAL" "élément non I32")
      items := items.push x
    return .vector items
  | .vectorLength, [a] =>
    let .vector items ← evaluate rt depth locals a | throw (t.issue "INTERNAL" "vecteur attendu")
    return .num (Int.ofNat items.size)
  | .vectorGet, [a, b] =>
    let .vector items ← evaluate rt depth locals a | throw (t.issue "INTERNAL" "vecteur attendu")
    let .num i ← evaluate rt depth locals b | throw (t.issue "INTERNAL" "indice non I32")
    if i < 0 then throw (t.issue "VECTOR_INDEX" "indice négatif")
    let some value := items[i.toNat]? | throw (t.issue "VECTOR_INDEX" "indice hors vecteur")
    return .num value
  | .vectorPush, [a, b] =>
    let .vector items ← evaluate rt depth locals a | throw (t.issue "INTERNAL" "vecteur attendu")
    let .num x ← evaluate rt depth locals b | throw (t.issue "INTERNAL" "élément non I32")
    if items.size >= maxVectorItems then throw (t.issue "VECTOR_LIMIT" "Vec[I32]")
    return .vector (items.push x)
  | .vectorSet, [a, b, c] =>
    let .vector items ← evaluate rt depth locals a | throw (t.issue "INTERNAL" "vecteur attendu")
    let .num i ← evaluate rt depth locals b | throw (t.issue "INTERNAL" "indice non I32")
    let .num x ← evaluate rt depth locals c | throw (t.issue "INTERNAL" "élément non I32")
    if i < 0 || i.toNat >= items.size then throw (t.issue "VECTOR_INDEX" "indice hors vecteur")
    return .vector (items.set! i.toNat x)
  | .success, [x] => return .success (← evaluate rt depth locals x)
  | .failure reason, [] => return .failure reason
  | .cases name errors, subject :: success :: branches =>
    match ← evaluate rt depth locals subject with
    | .success value => evaluate rt depth ((name, value) :: locals) success
    | .failure reason =>
      match _found : (errors.zip branches).lookup reason with
      | none => throw (t.issue "INTERNAL" s!"branche absente : {reason}")
      | some body => evaluate rt depth locals body
    | _ => throw (t.issue "INTERNAL" "Result attendu")
  | _, _ => throw (t.issue "INTERNAL" "arbre K invalide")
termination_by expr => (depth, 0, sizeOf expr)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
      subst_vars
      first
        | (have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
           simp only [Tree.node.sizeOf_spec] at h ⊢; omega)
        | (have h := List.sizeOf_lt_of_mem (mem_of_lookup_zip _found)
           simp only [Tree.node.sizeOf_spec, List.cons.sizeOf_spec]; omega)
        | (simp only [Tree.node.sizeOf_spec, List.cons.sizeOf_spec]; omega)

def checkClauses (rt : Runtime) (depth : Nat) (site : Token) (d : Decl Ty)
    (locals : Values) (pre : Bool) : EvalM Unit := do
  for c in d.clauses do
    if c.pre == pre then
      let actual ← try evaluate rt depth locals c.expr catch e =>
        if rt.tableProfile then
          throw {e with owner := some d.name.text, clause := some c.label}
        else throw e
      unless actual == .truth true do
        let t := if pre && site != d.name then site else c.label
        let observedResult := if pre then none else locals.lookup "result"
        throw {Issue.breach t pre d.name.text c.label with observedResult}
termination_by (depth, 1, 0)

def invoke (rt : Runtime) (depth : Nat) (site : Token) (d : Decl Ty) (args : List Value) :
    EvalM Value := do
  let locals := (d.params.map (·.1.text)).zip args
  checkClauses rt depth site d locals true
  let result ← try evaluate rt depth locals d.body catch e =>
    if rt.tableProfile && e.owner.isNone then throw {e with owner := some d.name.text}
    else throw e
  checkClauses rt depth site d (("result", result) :: locals) false
  return result
termination_by (depth, 2, 0)
end

private def readArg (ty : Ty) (s : String) : Except Issue Value := do
  if let .table .. := ty then return ← parseLiteral ty s
  if ty == .vector then
    return ← (parseLiteral ty s).mapError fun e =>
      if e.tag == "VECTOR_LIMIT" then e else Issue.mismatch "ARGUMENT" (toString ty) s
  if let .record .. := ty then
    return ← (parseLiteral ty s).mapError fun _ => Issue.mismatch "ARGUMENT" (toString ty) s
  if ty == .bool && (s == "true" || s == "false") then return .truth (s == "true")
  if ty == .i32 then
    if let some n := s.toInt? then
      if fitsI32 n then return .num n
  throw (Issue.mismatch "ARGUMENT" (toString ty) s)

structure UnitK where
  program : Program
  constants : Values
  records : List RecordDecl := []
  tables : List TableDecl := []

def build (sources : List Source) : Except Issue UnitK := do
  let (program, records, tables) ← compileLibrary sources
  let mut constants := []
  for d in program do
    if d.constant then
      let (v, _) ← (evaluate ⟨program, constants, !tables.isEmpty⟩ 100000 [] d.body).run 100000
      constants := (d.name.text, v) :: constants
  return {program, constants, records, tables}

def UnitK.renderConstants (u : UnitK) : List String :=
  u.constants.reverse.map fun (name, v) => s!"value {name} = {v.render}"

def UnitK.render (u : UnitK) : String :=
  String.intercalate "\n" (Front.render u.program u.records u.tables :: u.renderConstants)

private def arguments (d : Decl Ty) (args : List String) : Except Issue (List Value) := do
  if args.length != d.params.length then
    throw {Issue.mismatch "ARITY" (toString d.params.length) (toString args.length) with
      owner := some d.name.text}
  (d.params.zip args).mapM fun ((_, ty), arg) =>
    (readArg ty arg).mapError fun e =>
      if e.tag == "TABLE_LITERAL" then {e with owner := some d.name.text} else e

mutual
private def valueMatches : Ty → Value → Bool
  | .i32, .num n => fitsI32 n
  | .vector, .vector items => items.size ≤ maxVectorItems && items.all fitsI32
  | .bool, .truth _ => true
  | .record name fields, .record actual values =>
    name == actual && fieldsMatch fields values
  | .table name capacity _, .table actual entries =>
    name == actual && TableEntry.valid capacity entries
  | .outcome ty _, .success x => valueMatches ty x
  | .outcome _ reasons, .failure reason => reasons.contains reason
  | _, _ => false

private def fieldsMatch : List (String × Ty) → Values → Bool
  | [], [] => true
  | (label, ty) :: fields, (k, v) :: values =>
    label == k && valueMatches ty v && fieldsMatch fields values
  | _, _ => false
end

-- Re-evaluate a proposed observation against the contract, not the body.
def UnitK.checkCandidate (u : UnitK) (d : Decl Ty) (args : List String)
    (candidate : Option Value) : Except Issue Unit := do
  let locals := (d.params.map (·.1.text)).zip (← arguments d args)
  let rt : Runtime := ⟨u.program, u.constants, !u.tables.isEmpty⟩
  let (_, fuel) ← (checkClauses rt 100000 d.name d locals true).run 100000
  if let some v := candidate then
    unless valueMatches d.output v do throw {tag := "CANDIDATE_TYPE"}
    (checkClauses rt fuel d.name d (("result", v) :: locals) false).run' fuel

-- COMP-2 uses the old domain. Evaluate the proposed guarantee on its own,
-- without silently introducing the new precondition into that implication.
def UnitK.checkPost (u : UnitK) (d : Decl Ty) (args : List String) (v : Value) :
    Except Issue Unit := do
  let locals := (d.params.map (·.1.text)).zip (← arguments d args)
  unless valueMatches d.output v do throw {tag := "CANDIDATE_TYPE"}
  (checkClauses ⟨u.program, u.constants, !u.tables.isEmpty⟩ 100000 d.name d
    (("result", v) :: locals) false).run' 100000

def defaultEvalFuel : Nat := 100000

def UnitK.prepareRun (u : UnitK) (name : String) (fixedArgs : List String) :
    Except Issue (List String → Nat → Except Issue (Value × Nat)) := do
  let some d := u.program.find? (fun d => !d.constant && d.name.text == name)
    | throw {tag := "ENTRY", detail := name}
  let fixed ← arguments {d with params := d.params.take fixedArgs.length} fixedArgs
  let remaining := {d with params := d.params.drop fixedArgs.length}
  return fun args fuel => do
    let values ← arguments remaining args
    (invoke ⟨u.program, u.constants, !u.tables.isEmpty⟩ fuel d.name d (fixed ++ values)).run fuel

def UnitK.runWithFuel (u : UnitK) (name : String) (args : List String) (fuel : Nat) :
    Except Issue (Value × Nat) := do
  (← u.prepareRun name []) args fuel

def UnitK.run (u : UnitK) (name : String) (args : List String) : Except Issue Value := do
  return (← u.runWithFuel name args defaultEvalFuel).1

end Pendula.Front
