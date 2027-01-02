import Pendula.Proof.Model
import Pendula.Proof.Reader

set_option autoImplicit false

namespace Pendula.Proof

open Pendula.Front

structure Obligation where
  decl : Decl Ty
  model : Model
  sites : Array Issue
  tableProfile : Bool := false

-- The mark of a function whose formulas are over the budget: its model is `Model.refused`
-- and not the program, so nothing is searched or shown for it. It sits among the fault
-- sites, and not in a field of its own, which `TestTables.lean` would have to give.
def Obligation.overBudgetSite : Issue := {tag := "NOT_BUILT"}

def Obligation.notBuilt (o : Obligation) : Bool :=
  o.sites.any (·.tag == Obligation.overBudgetSite.tag)

def maxSymbolicSteps := 4096
def maxFormulaSize := 5000000 -- nodes of one formula to prove

private structure Work where
  fuel : Nat := maxSymbolicSteps
  sites : Array Issue := #[]

private abbrev Build := StateT Work (Except String)
private abbrev Bindings := List (String × Sym)

private structure Context where
  program : Program
  constants : Bindings
  decl : Decl Ty
  locals : Bindings
  clause : Option Token := none
  tableProfile : Bool := false

private def step : Build Unit := do
  let w ← get
  if w.fuel == 0 then throw "SYMBOLIC_LIMIT"
  set {w with fuel := w.fuel - 1}

-- A shared Boolean binding can occur many times in the expanded tree.
-- Charge the full tree before reifying it, not just the source expressions.
private def countFormula (f : Formula) : Build Unit := do
  step
  match f with
  | .both a b | .either a b => countFormula a; countFormula b
  | .neg a => countFormula a
  | .test _ | .lit _ => pure ()

private def countValue : Sym → Build Unit
  | .num _ | .failure _ => pure ()
  | .flag f => countFormula f
  | .success x => countValue x
  | .record _ fields => do step; countFields fields
  | .table .. => do
    for _ in [:TableLayout.width TableLayout.capacity] do step
where
  countFields : List (String × Sym) → Build Unit
    | [] => pure ()
    | (_, x) :: rest => do step; countValue x; countFields rest

private def countFlow (t : Flow) : Build Unit := do
  step
  match t with
  | .branch g y n => countFormula g; countFlow y; countFlow n
  | .restrict g y => countFormula g; countFlow y
  | .stop (.returned x) => countValue x
  | .stop _ => pure ()

private def fault (msg : Issue) : Build Flow := do
  let w ← get
  set {w with sites := w.sites.push msg}
  return .stop (.fault w.sites.size)

private def ret (s : Sym) : Flow := .stop (.returned s)

-- Sequencing extends only successful paths; faults never become ordinary values.
private def next (t : Flow) (k : Sym → Build Flow) : Build Flow := do
  step
  match t with
  | .stop (.returned v) => k v
  | .stop e => return .stop e
  | .branch g y n => return .branch g (← next y k) (← next n k)
  | .restrict g y => return .restrict g (← next y k)

-- Symbolic variables and concrete witnesses consume the same depth-first layout.
def fromSlots {α : Type} (leaf : Ty → Nat → Except String α)
    (record : String → List (String × α) → α)
    (table : String → Nat → Except String α) (ty : Ty) : StateT Nat (Except String) α := do
  match ty with
  | .record name fields =>
    if fields.isEmpty then throw s!"READER_RECORD: {name}"
    return record name (← readFields fields)
  | .table name capacity _ =>
    unless capacity == TableLayout.capacity do throw s!"READER_TYPE: {name}"
    let i ← get
    set (i + TableLayout.width capacity)
    liftExcept (table name i)
  | .i32 | .bool | .math | .outcome .. =>
    let i ← get
    set (i + 1)
    liftExcept (leaf ty i)
  | .vector => throw "READER_VECTOR_UNSUPPORTED"
where
  readFields : List (String × Ty) → StateT Nat (Except String) (List (String × α))
    | [] => pure []
    | (label, t) :: rest => do
      let x ← fromSlots leaf record table t
      return (label, x) :: (← readFields rest)

def inputBindings {α : Type} (d : Decl Ty) (read : Ty → StateT Nat (Except String) α) :
    Except String (List (String × α)) :=
  (d.params.mapM fun (id, ty) => do return (Token.text id, ← read ty)).run' 0

private def scalar (ty : Ty) (slot : Nat) : Except String (Formula × Sym) :=
  match ty with
  | .i32 => .ok (.test ⟨.var slot, .const 4294967295⟩, .num (.input slot))
  | .bool => .ok (.test ⟨.var slot, .const 1⟩, .flag (.test ⟨.const 1, .var slot⟩))
  | _ => .error "READER_SCALAR: paramètre non scalaire"

private def boundedBindings (xs : List (String × Formula × Sym)) : Formula × Bindings :=
  (xs.foldl (fun bounds x => .both bounds x.2.1) (.lit true),
   xs.map fun (name, _, value) => (name, value))

private def symbolic : Ty → StateT Nat (Except String) (Formula × Sym) :=
  let record := fun name fields =>
    let (bounds, values) := boundedBindings fields
    (bounds, .record name values)
  let table := fun name slot =>
    let entry := fun i =>
      let offset := slot + TableLayout.entryOffset i
      SymbolicEntry.mk (.input offset) (.input (offset + 1)) (.input (offset + 2))
    let contents : SymbolicTable := ⟨.var slot, entry 0, entry 1⟩
    .ok (contents.valid, .table name contents)
  fromSlots scalar record table

private def alternatives (ty : Ty) (slot : Nat) : Except String Flow := do
  match ty with
  | .outcome payload reasons =>
    let (bounds, value) ← (symbolic payload).run' slot
    -- Tag 0 means success. Each other tag has a single observable error,
    -- independently of the values in the unused payload slots.
    let tag := Lin.var (slot + payload.width)
    let mut choices := Flow.stop .outside
    for i in (List.range reasons.length).reverse do
      choices := .branch (.test ⟨tag, .const (i + 1)⟩) (ret (.failure i)) choices
    let ok := Formula.test ⟨tag, .const 0⟩
    if let .table .. := payload then
      return .branch ok (.restrict bounds (ret (.success value))) choices
    else
      return .branch bounds (.branch ok (ret (.success value)) choices) (.stop .outside)
  | _ =>
    let (bounds, value) ← (symbolic ty).run' slot
    if let .table .. := ty then return .restrict bounds (ret value)
    return .branch bounds (ret value) (.stop .outside)

private def hasTable : Sym → Bool
  | .table .. | .success (.table ..) => true
  | _ => false

private def binary (ctx : Context) (t : Token) (ty : Ty) (op : String) (x y : Sym) : Build Flow := do
  match op, x, y with
  | "=", _, _ | "!=", _, _ =>
    let f := if op == "=" then x.same y else .neg (x.same y)
    if hasTable x || hasTable y then countFormula f
    return ret (.flag f)
  | "and", .flag a, .flag b => return ret (.flag (.both a b))
  | "or", .flag a, .flag b => return ret (.flag (.either a b))
  | "<=", .num a, .num b => return ret (.flag (a.le b))
  | ">=", .num a, .num b => return ret (.flag (b.le a))
  | "<", .num a, .num b => return ret (.flag (.neg (b.le a)))
  | ">", .num a, .num b => return ret (.flag (.neg (a.le b)))
  | "+", .num a, .num b | "-", .num a, .num b =>
    let result := if op == "+" then a.add b else a.sub b
    if ty == .math then return ret (.num result)
    let failure ← fault { t.issue "OVERFLOW" op with owner := some ctx.decl.name.text, clause := ctx.clause }
    return .branch result.inRange (ret (.num result)) failure
  | _, _, _ => throw (t.message "READER_OPERATOR" op)

private def tableBranch (guard : Formula) (yes no : Flow) : Build Flow := do
  countFormula guard
  return .branch guard yes no

private def tableValue (name : String) (contents : SymbolicTable) (success : Bool) : Build Flow := do
  let value := Sym.table name contents
  countValue value
  return ret (if success then .success value else value)

private def tableOperation (t : Token) (ty : Ty) (op : Op) (args : List Sym) : Build Flow := do
  match op, args with
  | .tableEmpty name, [] => tableValue name .empty false
  | .tableGet, [.table _ table, .num key] =>
    let .outcome (.record payload _) _ := ty | throw (t.message "READER_TYPE" t.text)
    let found := fun e : SymbolicEntry =>
      ret (.success (.record payload [("quantite", .num e.quantite), ("titulaire", .num e.titulaire)]))
    let tail ← tableBranch (table.hasKeyAt 1 key) (found table.second) (ret (.failure 0))
    tableBranch (table.hasKeyAt 0 key) (found table.first) tail
  | .tableInsert, [.table name table, .num key, .num q, .num h] =>
    let entry : SymbolicEntry := ⟨key, q, h⟩
    let left ← tableValue name (.pair entry table.first) true
    let right ← tableValue name (.pair table.first entry) true
    let single ← tableValue name (.singleton entry) true
    let sorted ← tableBranch (key.le table.first.key) left right
    let fresh ← tableBranch (table.active 0) sorted single
    let room ← tableBranch (table.active 1) (ret (.failure 1)) fresh
    tableBranch (.either (table.hasKeyAt 0 key) (table.hasKeyAt 1 key)) (ret (.failure 0)) room
  | .tableRemove, [.table name table, .num key] =>
    let second ← tableValue name (.singleton table.second) true
    let first ← tableValue name (.singleton table.first) true
    let empty ← tableValue name .empty true
    let afterFirst ← tableBranch (table.active 1) second empty
    let afterSecond ← tableBranch (table.hasKeyAt 1 key) first (ret (.failure 0))
    tableBranch (table.hasKeyAt 0 key) afterFirst afterSecond
  | _, _ => throw (t.message "READER_SHAPE" t.text)

private def pre (d : Decl Ty) := d.clauses.filter (·.pre)
private def post (d : Decl Ty) := d.clauses.filter (!·.pre)

-- Bounds the recursion, so that Lean accepts it. Every level spends a step or ends within two,
-- so a depth of 2 * maxSymbolicSteps + 2 is never what refuses.
private def maxDepth := 1000000

mutual
private def evaluate (depth : Nat) (ctx : Context) (expr : K) : Build Flow := do
  let depth + 1 := depth | throw "SYMBOLIC_LIMIT"
  step
  let .node t ty op args := expr
  let go := evaluate depth ctx
  match op, args with
  | .number n, [] => return ret (.num (.const n))
  | .boolean b, [] => return ret (.flag (.lit b))
  | .ref name, [] =>
    let some x := ctx.locals.lookup name <|> ctx.constants.lookup name
      | throw (t.message "READER_NAME" name)
    return ret x
  | .record name labels, fields =>
    let .record declared layout := ty | throw (t.message "READER_TYPE" name)
    unless name == declared && !layout.isEmpty do throw (t.message "READER_TYPE" name)
    arguments depth ctx fields [] fun values => do
      let some ordered := orderedFields layout labels values
        | throw (t.message "READER_SHAPE" name)
      return ret (.record name ordered)
  | .tableEmpty _, _ | .tableGet, _ | .tableInsert, _ | .tableRemove, _ =>
    arguments depth ctx args [] (tableOperation t ty op)
  | .field name, [arg] =>
    next (← go arg) fun x => do
      let .record _ fields := x | throw (t.message "READER_TYPE" name)
      let some value := fields.lookup name | throw (t.message "READER_NAME" name)
      return ret value
  | .bind name, [value, body] =>
    next (← go value) fun x => evaluate depth {ctx with locals := (name, x) :: ctx.locals} body
  | .branch, [guard, y, n] =>
    next (← go guard) fun x => do
      let .flag b := x | throw (t.message "READER_TYPE" "if")
      return .branch b (← go y) (← go n)
  | .negate, [arg] =>
    next (← go arg) fun x => do
      let .flag b := x | throw (t.message "READER_TYPE" "not")
      return ret (.flag (.neg b))
  | .widen, [arg] => go arg
  | .binary "implies", [a, b] =>
    next (← go a) fun x => do
      let .flag g := x | throw (t.message "READER_TYPE" "implies")
      return .branch g (← go b) (ret (.flag (.lit true)))
  | .binary symbol, [a, b] =>
    next (← go a) fun x => do next (← go b) fun y => binary ctx t ty symbol x y
  | .success, [value] => next (← go value) fun x => pure (ret (.success x))
  | .failure reason, [] =>
    let .outcome _ reasons := ty | throw (t.message "READER_TYPE" "error")
    let some idx := reasons.findIdx? (· == reason) | throw (t.message "UNKNOWN_ERROR" reason)
    return ret (.failure idx)
  | .cases name errors, subject :: ok :: branches =>
    let .outcome _ reasons := subject.ty | throw (t.message "READER_TYPE" "case")
    next (← go subject) fun x => do
      match x with
      | .success v => evaluate depth {ctx with locals := (name, v) :: ctx.locals} ok
      | .failure idx =>
        let some reason := reasons[idx]? | throw (t.message "READER_TAG" "case")
        let some body := (errors.zip branches).lookup reason
          | throw (t.message "CASE_MISSING" reason)
        go body
      | _ => throw (t.message "READER_TYPE" "case")
  | .call name, actuals =>
    let some d := ctx.program.find? (·.name.text == name)
      | throw (t.message "READER_NAME" name)
    arguments depth ctx actuals [] fun vs => do
      let callee := {ctx with decl := d, locals := (d.params.map (·.1.text)).zip vs, clause := none}
      clauses depth callee (pre d) (some t) (implementation depth callee)
  | _, _ => throw (t.message "READER_SHAPE" "K/2")

private def arguments (depth : Nat) (ctx : Context) (args : List K) (vs : List Sym)
    (k : List Sym → Build Flow) : Build Flow := do
  let depth + 1 := depth | throw "SYMBOLIC_LIMIT"
  match args with
  | [] => k vs.reverse
  | a :: rest => next (← evaluate depth ctx a) fun x => arguments depth ctx rest (x :: vs) k

-- A failed root precondition or a disallowed candidate excludes that choice.
-- A failed call precondition or actual postcondition is a fault instead.
private def clauses (depth : Nat) (ctx : Context) (cs : List (Clause Ty)) (site : Option Token)
    (onPass : Build Flow) : Build Flow := do
  let depth + 1 := depth | throw "SYMBOLIC_LIMIT"
  match cs with
  | [] => onPass
  | c :: rest =>
    let check ← evaluate depth {ctx with clause := some c.label} c.expr
    next check fun x => do
      let .flag condition := x | throw (c.label.message "READER_TYPE" "clause")
      if ctx.tableProfile && site.isNone then
        return .restrict condition (← clauses depth ctx rest site onPass)
      let failure ← match site with
        | none => pure (Flow.stop .outside)
        | some t =>
          let whereAt := if c.pre then t else c.label
          fault (Issue.breach whereAt c.pre ctx.decl.name.text c.label)
      return .branch condition (← clauses depth ctx rest site onPass) failure

private def implementation (depth : Nat) (ctx : Context) : Build Flow := do
  let depth + 1 := depth | throw "SYMBOLIC_LIMIT"
  next (← evaluate depth ctx ctx.decl.body) fun result =>
    clauses depth {ctx with locals := ("result", result) :: ctx.locals} (post ctx.decl)
      (some ctx.decl.name) (pure (ret result))
end

-- The size of a formula is counted on the flows, before it is built: "unique" is the
-- contract times itself. `room` is what is left of the budget; the count stops when it
-- runs out, so it never costs more than the budget.
def chargeNodes (n room : Nat) : Option Nat := if n ≤ room then some (room - n) else none

def formulaSize : Formula → Nat
  | .lit _ | .test _ => 1
  | .neg a => 1 + formulaSize a
  | .both a b | .either a b => 1 + formulaSize a + formulaSize b

/-- What is left of `room` after `t.query`, whose exits `q` charges. An upper bound. It
is exact without tables. A restriction, which tables bring, can build less than what is
charged: up to about 2.5 times less on random models (review of issue 64). -/
def chargeQuery (q : Exit → Nat → Option Nat) : Flow → Nat → Option Nat
  | .stop out, room => q out room
  | .branch g y n, room => do
    let room ← chargeNodes (4 + 2 * formulaSize g) room
    chargeQuery q n (← chargeQuery q y room)
  | .restrict g y, room => do
    let room ← chargeNodes (4 + 2 * formulaSize g) room
    q .outside (← chargeQuery q y room)

/-- Whether each of the four formulas of `m` has at most `cap` nodes. -/
def Model.fits (m : Model) (cap : Nat := maxFormulaSize) : Bool := Option.isSome do
  let one := fun (_ : Exit) room => chargeNodes 1 room
  let domain := cap - (← chargeQuery one m.entry cap)
  -- violation: two queries of the entry, the domain and the body
  discard <| chargeQuery one m.checkedBody (← chargeNodes (2 + 2 * domain) cap)
  let room ← chargeNodes (1 + domain) cap
  discard <| chargeQuery one m.left room
  discard <| chargeQuery (fun a => chargeQuery (fun b => chargeNodes (formulaSize (a.different b)))
    m.right) m.left room

/-- Stands for a formula that is not built. It is small, true for every input, and over
the branch limits (512 branches). -/
def overBudget : Formula :=
  (List.range 9).foldl (fun f _ => .both f (.either (.lit true) (.lit true))) (.lit true)

/-- The model of a function whose formulas are over the budget: each of its goals stays
open, with `BRANCH_LIMIT`, and the other functions are still checked. No proof closes its
four formulas, as each holds for some input. A witness of its domain is still accepted:
the evaluator runs the real precondition on it. -/
def Model.refused : Model :=
  let returns := fun b => Flow.stop (.returned (.flag (.lit b)))
  ⟨.branch overBudget (returns true) (.stop .outside), .stop .outside,
    .branch (.test ⟨.var 0, .const 0⟩) (.stop (.fault 0)) (returns true), returns false⟩

def Model.budgeted (m : Model) (cap : Nat := maxFormulaSize) : Model :=
  if m.fits cap then m else .refused

private def describe (ctx : Context) : Build Model := do
  let params ← liftExcept (inputBindings ctx.decl symbolic)
  let (inputs, locals) := boundedBindings params
  let ctx := {ctx with locals}
  let allowed ← clauses maxDepth ctx (pre ctx.decl) none (pure (ret (.flag (.lit true))))
  let entry := if locals.any (hasTable ·.2) then
    Flow.restrict inputs allowed else Flow.branch inputs allowed (.stop .outside)
  let candidate := fun (slot : Nat) => do
    let choices ← liftExcept (alternatives ctx.decl.output slot)
    next choices fun v =>
      clauses maxDepth {ctx with locals := ("result", v) :: locals} (post ctx.decl) none (pure (ret v))
  let n := ctx.decl.inputSlots
  let m : Model := ⟨entry, ← implementation maxDepth ctx, ← candidate n, ← candidate (n + ctx.decl.resultSlots)⟩
  for flow in [entry, m.checkedBody, m.left, m.right] do countFlow flow
  return m

def obligations (f : Snapshot.Frozen) : Except String (List Obligation) := do
  Reader.validate f
  let tableProfile := !f.unit.tables.isEmpty
  let mut constants := []
  let mut goals := #[]
  for d in f.unit.program do
    -- The step limit is per declaration: say which one hit it, and where.
    let named := fun {α : Type} (x : Except String α) => x.mapError fun e =>
      if e == "SYMBOLIC_LIMIT" then d.name.message e d.name.text else e
    let ctx : Context := {program := f.unit.program, constants, decl := d, locals := [], tableProfile}
    if d.constant then
      let (trace, work) ← named ((evaluate maxDepth ctx d.body).run {})
      named ((countFlow trace).run' work)
      let .returned value := trace.run [] | throw (d.name.message "READER_CONSTANT" d.name.text)
      let v ← match value with
        | .num n => pure (Value.num (n.value []))
        | .flag b => pure (Value.truth (b.eval []))
        | _ => throw (d.name.message "READER_CONSTANT" d.name.text)
      unless f.unit.constants.lookup d.name.text == some v do
        throw (d.name.message "READER_CONSTANT" d.name.text)
      constants := (d.name.text, value) :: constants
    else
      let (model, work) ← named ((describe ctx).run {})
      let sites := if model.fits then work.sites else #[Obligation.overBudgetSite]
      goals := goals.push {decl := d, model := model.budgeted, sites, tableProfile}
  if goals.isEmpty then throw "INDETERMINATE: aucune fonction à contrôler"
  return goals.toList

end Pendula.Proof
