import Std

set_option autoImplicit false

namespace Pendula.Front

structure Token where
  file : String
  line : Nat
  column : Nat
  text : String
  deriving BEq, Inhabited

def Token.message (t : Token) (code detail : String) : String :=
  s!"{t.file}:{t.line}:{t.column}: {code}: {detail}"

structure TableEntry where
  key : Int
  quantite : Int
  titulaire : Int
  deriving BEq

inductive Value where
  | num (n : Int)
  | truth (b : Bool)
  | vector (items : Array Int)
  | record (name : String) (fields : List (String × Value))
  -- Only present entries, in strictly increasing signed key order.
  | table (name : String) (entries : List TableEntry)
  | success (v : Value)
  | failure (reason : String)

-- Written by hand: `deriving BEq` yields an opaque function on this nested type,
-- about which nothing can be proved.
mutual
def Value.beq : Value → Value → Bool
  | .num a, .num b => a == b
  | .truth a, .truth b => a == b
  | .vector a, .vector b => a == b
  | .record a xs, .record b ys => a == b && Value.beqFields xs ys
  | .table a xs, .table b ys => a == b && xs == ys
  | .success a, .success b => Value.beq a b
  | .failure a, .failure b => a == b
  | _, _ => false

def Value.beqFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (k, a) :: xs, (l, b) :: ys => k == l && Value.beq a b && Value.beqFields xs ys
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

structure Issue where
  tag : String
  location : Option Token := none
  detail : String := ""
  owner : Option String := none
  clause : Option Token := none
  expected : Option String := none
  actual : Option String := none
  observedResult : Option Value := none
  deriving Inhabited

def Token.issue (t : Token) (tag detail : String) : Issue :=
  {tag, location := some t, detail}

def Issue.mismatch (tag expected actual : String) (location : Option Token := none) : Issue :=
  {tag, location, expected := some expected, actual := some actual,
   detail := s!"{expected} attendu, trouvé « {actual} »"}

def Issue.breach (t : Token) (pre : Bool) (owner : String) (clause : Token) : Issue :=
  { tag := if pre then "PRECONDITION" else "POSTCONDITION"
    location := some t, owner := some owner, clause := some clause
    detail := s!"{owner}::{clause.text}" }

instance : ToString Issue where
  toString e := match e.location with
    | some t => t.message e.tag e.detail
    | none => s!"{e.tag}: {e.detail}"

def fitsI32 (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

def maxVectorItems : Nat := 8192

def TableEntry.valid (capacity : Nat) (entries : List TableEntry) : Bool :=
  entries.length <= capacity &&
    entries.all (fun e => fitsI32 e.key && fitsI32 e.quantite && fitsI32 e.titulaire) &&
    (entries.zip entries.tail).all (fun (a, b) => a.key < b.key)

namespace TableLayout

def capacity : Nat := 2
def entryOffset (index : Nat) : Nat := 1 + 3 * index
def width (capacity : Nat) : Nat := entryOffset capacity
def zeroI32 : Nat := 2147483648

end TableLayout

def tableUnsupported : String := "TABLE_UNSUPPORTED"

inductive Ty where
  | i32 | bool | math | vector
  -- Only unresolved references have an empty layout.
  | record (name : String) (fields : List (String × Ty))
  | table (name : String) (capacity : Nat) (payload : String)
  | outcome (payload : Ty) (errors : List String)
  deriving Inhabited

-- Written by hand, like the equality of `Value`: the derived one is opaque.
mutual
def Ty.beq : Ty → Ty → Bool
  | .i32, .i32 => true
  | .bool, .bool => true
  | .math, .math => true
  | .vector, .vector => true
  | .record a xs, .record b ys => a == b && Ty.beqFields xs ys
  | .table a m p, .table b n q => a == b && m == n && p == q
  | .outcome a es, .outcome b fs => Ty.beq a b && es == fs
  | _, _ => false

def Ty.beqFields : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (k, a) :: xs, (l, b) :: ys => k == l && Ty.beq a b && Ty.beqFields xs ys
  | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩

def Ty.render : Ty → String
  | .i32 => "I32"
  | .bool => "Bool"
  | .math => "Int"
  | .vector => "Vec[I32]"
  | .record name _ => name
  | .table name .. => name
  | .outcome ty errors => "Result<" ++ String.intercalate "," (ty.render :: errors) ++ ">"

instance : ToString Ty := ⟨Ty.render⟩

-- Bound expanded layouts, including nested records, before storing them.
def maxRecordNodes := 64

private def Ty.measure (recordCost : Nat) : Ty → Nat
  | .record _ fields => recordCost + (fields.map fun f => f.2.measure recordCost).sum
  | .table _ capacity _ => recordCost + TableLayout.width capacity
  | .outcome ty _ => ty.measure recordCost + 1
  | _ => 1
termination_by ty => sizeOf ty
decreasing_by
  · rename_i f h
    have h' := List.sizeOf_lt_of_mem h
    cases f
    simp_all only [Prod.mk.sizeOf_spec, Ty.record.sizeOf_spec]
    omega
  · simp_wf; omega

def Ty.nodes (ty : Ty) := ty.measure 1
def Ty.width (ty : Ty) := ty.measure 0

def Ty.hasVector : Ty → Bool
  | .vector => true
  | .record _ fields => fields.any (·.2.hasVector)
  | .outcome payload _ => payload.hasVector
  | _ => false
termination_by ty => sizeOf ty
decreasing_by
  · rename_i f h
    have h' := List.sizeOf_lt_of_mem h
    cases f
    simp_all only [Prod.mk.sizeOf_spec, Ty.record.sizeOf_spec]
    omega
  · simp_wf; omega

-- Evaluate in source order, then store in declaration order.
def orderedFields {α : Type} (layout : List (String × Ty)) (labels : List Token)
    (values : List α) : Option (List (String × α)) := do
  guard (labels.length == layout.length && values.length == layout.length)
  let pairs := (labels.map (·.text)).zip values
  layout.mapM fun (name, _) => do return (name, ← pairs.lookup name)

inductive Op where
  | number (n : Int)
  | boolean (b : Bool)
  | ref (name : String)
  | call (name : String)
  | record (name : String) (fields : List Token)
  | tableEmpty (name : String)
  | tableGet | tableInsert | tableRemove
  | field (name : String)
  | binary (symbol : String)
  | negate | widen | branch
  | bind (name : String)
  | iterate (index state : Token)
  | vectorLiteral | vectorLength | vectorGet | vectorPush | vectorSet
  | success | failure (reason : String)
  | cases (binder : String) (errors : List String)
  deriving BEq, Inhabited

def Op.tableArity : Op → Option Nat
  | .tableEmpty _ => some 0
  | .tableGet | .tableRemove => some 2
  | .tableInsert => some 4
  | _ => none

def Op.isTable (op : Op) : Bool := op.tableArity.isSome

-- The parser has no authority to attach a type or qualify a local reference.
inductive Tree (α : Type) where
  | node (token : Token) (annotation : α) (op : Op) (children : List (Tree α))
  deriving Inhabited

abbrev Raw := Tree Unit
abbrev K := Tree Ty

def Tree.loc {α : Type} : Tree α → Token
  | .node t .. => t

def Tree.ty : K → Ty
  | .node _ t .. => t

structure Clause (α : Type) where
  label : Token
  pre : Bool
  expr : Tree α

structure Decl (α : Type) where
  name : Token
  constant : Bool
  params : List (Token × Ty)
  output : Ty
  clauses : List (Clause α)
  body : Tree α

def Decl.inputSlots (d : Decl Ty) : Nat :=
  (d.params.map fun p => p.2.width).sum

-- Preserve the two slots per candidate of scalar certificates.
def Decl.resultSlots (d : Decl Ty) : Nat := max 2 d.output.width

def Decl.totalSlots (d : Decl Ty) : Nat := d.inputSlots + 2 * d.resultSlots

structure RecordDecl where
  name : Token
  fields : List (Token × Ty)
  deriving BEq

def RecordDecl.ty (r : RecordDecl) : Ty :=
  .record r.name.text (r.fields.map fun (t, ty) => (t.text, ty))

def RecordDecl.render (r : RecordDecl) : String :=
  let fields := r.fields.map fun (t, ty) => s!"{t.text}:{ty}"
  s!"record {r.name.text}(" ++ String.intercalate "," fields ++ ")"

structure TableDecl where
  name : Token
  capacity : Nat
  payload : Token
  deriving BEq

def TableDecl.ty (t : TableDecl) : Ty :=
  .table t.name.text t.capacity t.payload.text

def TableDecl.render (t : TableDecl) : String :=
  s!"table {t.name.text}[{t.capacity}]({t.payload.text})"

structure Source where
  name : Token
  imports : List Token
  decls : List (Decl Unit)
  records : List RecordDecl := []
  tables : List TableDecl := []

abbrev Program := List (Decl Ty)

def Op.render : Op → String
  | .number n => toString n
  | .boolean b => toString b
  | .ref name => "ref " ++ name
  | .call name => "call " ++ name
  | .record name fields => "record " ++ name ++ " " ++ String.intercalate "," (fields.map (·.text))
  | .tableEmpty name => "table_empty " ++ name
  | .tableGet => "table_get"
  | .tableInsert => "table_insert"
  | .tableRemove => "table_remove"
  | .field name => "field " ++ name
  | .binary sym => sym
  | .negate => "not"
  | .widen => "as_int"
  | .branch => "if"
  | .bind name => "bind " ++ name
  | .iterate index state => "iterate " ++ index.text ++ " " ++ state.text
  | .vectorLiteral => "vec"
  | .vectorLength => "vec_length"
  | .vectorGet => "vec_get"
  | .vectorPush => "vec_push"
  | .vectorSet => "vec_set"
  | .success => "ok"
  | .failure reason => "error " ++ reason
  | .cases binder errors => "case ok:" ++ binder ++ " " ++ String.intercalate " " errors

partial def Tree.render : K → String
  | .node _ ty op children =>
    "(" ++ String.intercalate " " (toString ty :: op.render :: children.map Tree.render) ++ ")"

def Decl.render (d : Decl Ty) (includeBody : Bool) : String := Id.run do
  let params := d.params.map fun (t, ty) => s!"{t.text}:{ty}"
  let head := if d.constant then "const" else "fn"
  let mut lines := #[s!"{head} {d.name.text}({String.intercalate "," params}) -> {d.output}"]
  for c in d.clauses do
    let kind := if c.pre then "requires" else "ensures"
    lines := lines.push s!"  {kind} {c.label.text}: {c.expr.render}"
  if includeBody then lines := lines.push s!"  body: {d.body.render}"
  return String.intercalate "\n" lines.toList

def render (program : Program) (records : List RecordDecl := [])
    (tables : List TableDecl := []) : String :=
  String.intercalate "\n" ("pendula-k/2 proof=none" ::
    records.map RecordDecl.render ++ tables.map TableDecl.render ++ program.map (·.render true))

end Pendula.Front
