import Pendula.Proof.Reader

set_option autoImplicit false

namespace Pendula.ReadingFidelity4S

open Pendula.Front

private abbrev Trace (α : Type) := List (α × Op × Nat)

-- Preorder with arities preserves the tree and child order, but not token sites.
private def project {α : Type} : Tree α → Trace α
  | .node _ annotation op children =>
    (annotation, op, children.length) :: children.attach.flatMap (fun x => project x.val)
termination_by tree => sizeOf tree
decreasing_by
  have h := List.sizeOf_lt_of_mem x.property
  simp_wf
  omega

private def erase (t : Trace Ty) : Trace Unit :=
  t.map fun (_, op, arity) => ((), op, arity)

private def ref (name : String) : Trace Ty := [(.i32, .ref name, 0)]
private def literal (n : Int) : Trace Ty := [(.i32, .number n, 0)]
private def binary (op : String) (left right : Trace Ty) : Trace Ty :=
  (.bool, .binary op, 2) :: (left ++ right)

private structure Scope where
  locals : List String
  imports : List String
  constants : List (String × String × Int)

private inductive Typed (s : Scope) : Ty → Trace Ty → Prop where
  | local (name : String) : name ∈ s.locals → Typed s .i32 (ref name)
  | imported (owner qualified : String) (value : Int) :
      owner ∈ s.imports → (owner, qualified, value) ∈ s.constants →
      fitsI32 value = true → Typed s .i32 (ref qualified)
  | number (n : Int) : fitsI32 n = true → Typed s .i32 (literal n)
  | comparison {op : String} {a b : Trace Ty} :
      op ∈ ([">=", "<", "="] : List String) →
      Typed s .i32 a → Typed s .i32 b → Typed s .bool (binary op a b)
  | connective {op : String} {a b : Trace Ty} :
      op ∈ (["and", "or"] : List String) →
      Typed s .bool a → Typed s .bool b → Typed s .bool (binary op a b)

-- The selected source spelling already qualifies every global reference.
private def Reads (s : Scope) (ty : Ty) (raw : Trace Unit) (typed : Trace Ty) : Prop :=
  raw = erase typed ∧ Typed s ty typed

private def maxScope : Scope := ⟨["a", "b", "result"], [], []⟩
private def stockScope (limit : Int) : Scope :=
  ⟨["stock", "request"], ["Policy"], [("Policy", "Policy::Limit", limit)]⟩

private def upper : Trace Ty :=
  binary "and" (binary ">=" (ref "result") (ref "a")) (binary ">=" (ref "result") (ref "b"))

private def member : Trace Ty :=
  binary "or" (binary "=" (ref "result") (ref "a")) (binary "=" (ref "result") (ref "b"))

private def available : Trace Ty :=
  binary "and" (binary ">=" (ref "stock") (literal 0))
    (binary "<" (ref "stock") (ref "Policy::Limit"))

private theorem upper_reading : Reads maxScope .bool (erase upper) upper :=
  have result := Typed.local (s := maxScope) "result" (.tail _ (.tail _ (.head _)))
  ⟨rfl, .connective (.head _)
    (.comparison (.head _) result (.local "a" (.head _)))
    (.comparison (.head _) result (.local "b" (.tail _ (.head _))))⟩

private theorem member_reading : Reads maxScope .bool (erase member) member :=
  have result := Typed.local (s := maxScope) "result" (.tail _ (.tail _ (.head _)))
  ⟨rfl, .connective (.tail _ (.head _))
    (.comparison (.tail _ (.tail _ (.head _))) result (.local "a" (.head _)))
    (.comparison (.tail _ (.tail _ (.head _))) result (.local "b" (.tail _ (.head _))))⟩

private theorem available_reading (limit : Int) (fits : fitsI32 limit = true) :
    Reads (stockScope limit) .bool (erase available) available :=
  have stock := Typed.local (s := stockScope limit) "stock" (.head _)
  ⟨rfl, .connective (.head _)
    (.comparison (.head _) stock (.number 0 rfl))
    (.comparison (.tail _ (.head _)) stock
      (.imported "Policy" "Policy::Limit" limit (.head _) (.head _) fits))⟩

#print axioms upper_reading
#print axioms member_reading
#print axioms available_reading

private def unique {α : Type} (byName : α → String) (name : String) (items : List α) :
    Except String α :=
  match items.filter (fun item => byName item == name) with
  | [item] => .ok item
  | _ => .error s!"4S_DECL: {name}"

private def signature {α : Type} (d : Decl α) (constant : Bool) (output : Ty)
    (params : List (String × Ty)) : Bool :=
  d.constant == constant && d.output == output && d.params.map (fun (t, ty) => (t.text, ty)) == params

private def checkClause (site label : String) (pre : Bool) (expected : Trace Ty)
    {scope : Scope} (_ : Reads scope .bool (erase expected) expected)
    (raw : Clause Unit) (typed : Clause Ty) : Except String Unit := do
  unless raw.label.text == label && typed.label.text == label && raw.pre == pre && typed.pre == pre do
    throw s!"4S_CLAUSE: {site}"
  unless project raw.expr == erase expected do throw s!"4S_RAW: {site}"
  unless project typed.expr == expected do throw s!"4S_TYPED: {site}"

private def checkMaximum (f : Snapshot.Frozen) : Except String Unit := do
  let src ← unique (·.name.text) "Demo" f.sources
  let raw ← unique (·.name.text) "maximum" src.decls
  let typed ← unique (·.name.text) "Demo::maximum" f.unit.program
  let params := [("a", Ty.i32), ("b", Ty.i32)]
  unless src.imports.isEmpty && signature raw false .i32 params && signature typed false .i32 params do
    throw "4S_SIGNATURE: Demo::maximum (MAX-1/MAX-2)"
  let ([ru, rm], [ku, km]) := (raw.clauses, typed.clauses)
    | throw "4S_ORDER: Demo::maximum::upper (MAX-1), Demo::maximum::member (MAX-2)"
  checkClause "Demo::maximum::upper (MAX-1)" "upper" false upper upper_reading ru ku
  checkClause "Demo::maximum::member (MAX-2)" "member" false member member_reading rm km

private def checkStock (f : Snapshot.Frozen) (limit : Int) (fits : fitsI32 limit = true) :
    Except String (Decl Ty) := do
  let stock ← unique (·.name.text) "Stock" f.sources
  let policy ← unique (·.name.text) "Policy" f.sources
  let raw ← unique (·.name.text) "reserve" stock.decls
  let typed ← unique (·.name.text) "Stock::reserve" f.unit.program
  unless stock.imports.map (·.text) == ["Policy"] do
    throw "4S_IMPORT: Stock::reserve::available (DOM-1), direct Policy"
  let params := [("stock", Ty.i32), ("request", Ty.i32)]
  let output := Ty.outcome .i32 ["Insufficient"]
  unless signature raw false output params && signature typed false output params do
    throw "4S_SIGNATURE: Stock::reserve::available (DOM-1)"
  let (rd :: rs, kd :: ks) := (raw.clauses, typed.clauses)
    | throw "4S_ORDER: Stock::reserve::available (DOM-1)"
  unless !(rs.any (·.label.text == "available")) && !(ks.any (·.label.text == "available")) do
    throw "4S_ORDER: Stock::reserve::available (DOM-1)"
  checkClause "Stock::reserve::available (DOM-1)" "available" true available
    (available_reading limit fits) rd kd
  let rc ← unique (·.name.text) "Limit" policy.decls
  let kc ← unique (·.name.text) "Policy::Limit" f.unit.program
  unless signature rc true .i32 [] && signature kc true .i32 [] &&
      rc.clauses.isEmpty && kc.clauses.isEmpty do
    throw "4S_CONSTANT: Stock::reserve::available (DOM-1), Policy::Limit:I32"
  unless project rc.body == erase (literal limit) && project kc.body == literal limit &&
      f.unit.constants.filter (·.1 == "Policy::Limit") == [("Policy::Limit", .num limit)] do
    throw "4S_VALUE: Stock::reserve::available (DOM-1), Policy::Limit"
  return typed

private def replaceOnce (text needle replacement : String) : IO String :=
  match text.splitOn needle with
  | [before, after] => pure (before ++ replacement ++ after)
  | _ => throw (IO.userError s!"4S_FIXTURE: expected one occurrence of {needle}")

private def prepare (dir : System.FilePath) : IO Snapshot.Frozen := do
  IO.ofExcept (← Snapshot.prepare dir)

private def checkMissingImport (f : Snapshot.Frozen) (reserve : Decl Ty) : IO Unit := do
  let some input := f.package.inputs.find? (·.path == "Stock.pdl")
    | throw (IO.userError "4S_FIXTURE: Stock.pdl")
  -- Keep the reference at the same site so the reader cannot reject on positions alone.
  let text ← replaceOnce input.text "import Policy;" ""
  let stock ← IO.ofExcept (parseSource input.path text)
  let sources := f.sources.map fun s => if s.name.text == "Stock" then stock else s
  let ⟨_, _, .node _ _ _ [_, .node _ _ _ [_, .node site _ _ []]]⟩ :: _ := reserve.clauses
    | throw (IO.userError "4S_FIXTURE: Stock::reserve::available (DOM-1), missing reference site")
  match build sources with
  | .error e =>
    unless e.tag == "IMPORT_REQUIRED" && e.location == some site &&
        e.owner == some "Stock::reserve" && e.clause.map (·.text) == some "available" do
      throw (IO.userError s!"4S_IMPORT_NEGATIVE: unexpected compiler diagnostic {e}")
  | .ok _ => throw (IO.userError "4S_IMPORT_NEGATIVE: compiler accepted missing import")
  match Proof.Reader.validate {f with sources} with
  | .error e =>
    unless e == site.message "READER_MISMATCH" site.text do
      throw (IO.userError s!"4S_IMPORT_NEGATIVE: unexpected reader diagnostic {e}")
  | .ok _ => throw (IO.userError "4S_IMPORT_NEGATIVE: reader accepted missing import")
  IO.println "4S_IMPORT_REJECTED Stock::reserve::available (DOM-1): IMPORT_REQUIRED, READER_MISMATCH"

private def checkIdentity (old new : Snapshot.Frozen) : IO Unit := do
  let oldSubject ← Snapshot.sha256 old.unit.render
  let newSubject ← Snapshot.sha256 new.unit.render
  let oldKeys ← old.moduleKeys
  let newKeys ← new.moduleKeys
  unless old.id != new.id && oldSubject != newSubject do
    throw (IO.userError "4S_IDENTITY: expected distinct snapshots and K/2 subjects")
  for moduleName in ["Policy", "Stock"] do
    let some before := oldKeys.lookup moduleName
      | throw (IO.userError s!"4S_IDENTITY: missing original {moduleName}")
    let some after := newKeys.lookup moduleName
      | throw (IO.userError s!"4S_IDENTITY: missing variant {moduleName}")
    unless before != after do throw (IO.userError s!"4S_IDENTITY: unchanged {moduleName}")
  IO.println s!"4S_IDENTITY limit=100 snapshot={old.id} subject={oldSubject}"
  IO.println s!"4S_IDENTITY limit=50 snapshot={new.id} subject={newSubject}"

private def checkLimitVariant (f : Snapshot.Frozen) (reserve : Decl Ty) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    for input in f.package.inputs do
      let text ← if input.path == "Policy.pdl" then
        replaceOnce input.text "const Limit: I32 = 100;" "const Limit: I32 = 50;"
      else pure input.text
      IO.FS.writeBinFile (dir / input.path) text.toUTF8
    let variant ← prepare dir
    IO.ofExcept (Proof.Reader.validate variant)
    match checkStock variant 100 rfl with
    | .error "4S_VALUE: Stock::reserve::available (DOM-1), Policy::Limit" => pure ()
    | .error e => throw (IO.userError s!"4S_LIMIT_NEGATIVE: {e}")
    | .ok _ => throw (IO.userError "4S_LIMIT_NEGATIVE: original oracle accepted limit=50")
    let changedReserve ← IO.ofExcept (checkStock variant 50 rfl)
    IO.println "4S_LIMIT_DISTINCT Stock::reserve::available (DOM-1): Policy::Limit:I32=50, not 100"
    checkIdentity f variant
    IO.ofExcept (f.unit.checkCandidate reserve ["75", "1"] none)
    match variant.unit.checkCandidate changedReserve ["75", "1"] none with
    | .error e =>
      unless e.tag == "PRECONDITION" && e.owner == some "Stock::reserve" &&
          e.clause.map (·.text) == some "available" do
        throw (IO.userError s!"4S_DOMAIN_75: unexpected diagnostic {e}")
    | .ok _ => throw (IO.userError "4S_DOMAIN_75: expected rejection at limit=50")
    IO.println "4S_DOMAIN_75 Stock::reserve::available (DOM-1): admitted at 100, PRECONDITION at 50"

def runExperiment : IO Unit := do
  unless (System.Platform.target.splitOn "-").contains "linux" do
    throw (IO.userError "4S_HOST: Linux only")
  let f ← prepare "examples"
  IO.ofExcept (Proof.Reader.validate f)
  IO.ofExcept (checkMaximum f)
  let reserve ← IO.ofExcept (checkStock f 100 rfl)
  IO.println s!"4S_AGREEMENT host={System.Platform.target}: Demo::maximum::upper (MAX-1), Demo::maximum::member (MAX-2)"
  IO.println "4S_AGREEMENT Stock::reserve::available (DOM-1): direct Policy, Policy::Limit:I32=100"
  checkMissingImport f reserve
  checkLimitVariant f reserve
  Snapshot.requireCurrent f "examples"
  IO.println "4S_DONE: structural agreement, reader validation and local derivations; no certificate verdict"

end Pendula.ReadingFidelity4S

def main : IO Unit := Pendula.ReadingFidelity4S.runExperiment
