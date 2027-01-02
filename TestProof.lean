import Pendula.Proof.Search
import Pendula.Proof.Replay
import Pendula.Render

set_option autoImplicit false

open Pendula Pendula.Front Pendula.Proof Pendula.Snapshot

private def checked {α : Type} (action : Control α) : IO α := do
  match ← action.run with
  | .ok value => return value
  | .error e => throw <| IO.userError (toString e.issue)

private def reject {α : Type} (code : String) (action : IO α) : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw <| IO.userError s!"acceptation inattendue : {code}"
  | .error e =>
    unless e.toString.contains code do throw <| IO.userError s!"{code} attendu, obtenu : {e}"

private def check (f : Frozen) (expected : Verdict) (messages : List String) : IO Certificate := do
  let generated ← Search.generate f
  let c ← IO.ofExcept (Certificate.decode generated.encode)
  let report ← checked (replay f c)
  let text := Diagnostics.reportText {verbose := true} report
  unless report.verdict == expected && messages.all (fun msg => text.contains msg) do
    throw <| IO.userError s!"{expected.label} et {messages} attendus\n{text}"
  return c

private def testCertificates (tmp : System.FilePath) : IO Unit := do
  let good ← reopen (← capture "examples-precise" tmp)
  let c ← check good .proved ["Precise::incrementOrKeep", "unique=PROVED", "publication=NO"]
  let original ← reopen (← capture "examples" tmp)
  let weak ← check original .refuted [
    "Demo::maximum [upper,member] domain=INHABITED execution=PROVED",
    "Demo::incrementOrKeep [monotone] domain=INHABITED execution=PROVED defined=PROVED unique=REFUTED",
    "NON_UNIQUE", "Stock::reserve"]
  reject "SNAPSHOT_OR_PROFILE" (checked (replay good weak))
  reject "K_SUBJECT" (checked (replay good {c with subject := weak.subject}))
  let first :: rest := c.records | throw <| IO.userError "certificat sans racine"
  reject "ROOT_INVENTORY" (checked (replay good {c with records := rest}))
  reject "ROOT_INVENTORY" (checked (replay good {c with records := first :: c.records}))
  let replace := fun r => checked (replay good {c with records := r :: rest})
  let .closed (row :: rows) := first.violation | throw <| IO.userError "branche absente"
  reject "WEIGHTS_SHAPE" (replace {first with violation := .closed rows})
  -- Correct dimensions, but no contradiction: only kernel reduction can accept the term.
  reject "KERNEL_TERM" (replace {first with violation := .closed (List.replicate row.length 0 :: rows)})
  reject "KERNEL_TERM" (replace {first with violation := first.domain})
  let pending ← replace {first with ambiguous := .unknown}
  unless pending.verdict == .indeterminate &&
      pending.findings.any (fun f => f.issue.tag == "OPEN" && f.obligation == some "unique") do
    throw <| IO.userError "but manquant accepté"
  let d :: ds := good.unit.program | throw <| IO.userError "programme vide"
  let swapped := {d with body := Tree.node d.body.loc d.output (.failure "Limit") []}
  let inconsistent := {good with unit := {good.unit with program := swapped :: ds}}
  reject "READER_MISMATCH" (IO.ofExcept (Reader.validate inconsistent))

private def testRecordReader (tmp : System.FilePath) : IO Unit := do
  let src := tmp / "record-reader"
  IO.FS.createDir src
  IO.FS.writeFile (src / "Pair.pdl") "module Pair;
    record Data { first:I32, second:I32 }
    fn get(x:Data) -> I32 ensures exact: result=x.first; { x.first }"
  let f ← reopen (← capture src tmp)
  IO.ofExcept (Reader.validate f)
  let cert ← Search.generate f
  reject "SNAPSHOT_OR_PROFILE" (checked (replay f {cert with format := formatVersion}))
  let [layout] := f.unit.records | throw <| IO.userError "schéma absent"
  let wrongLayout := {layout with fields := layout.fields.reverse}
  let reordered := {f with unit := {f.unit with records := [wrongLayout]}}
  reject "READER_MISMATCH" (IO.ofExcept (Reader.validate reordered))
  let [d] := f.unit.program | throw <| IO.userError "fonction absente"
  let .node t ty _ args := d.body
  let wrongField := {d with body := .node t ty (.field "second") args}
  let projected := {f with unit := {f.unit with program := [wrongField]}}
  reject "READER_MISMATCH" (IO.ofExcept (Reader.validate projected))
  let fields := (List.range 29).map fun i => s!"n{i}:I32"
  IO.FS.writeFile (src / "Pair.pdl") ("module Pair; record Wide { " ++
    String.intercalate "," fields ++ " } fn first(x:Wide) -> I32 ensures exact: result=x.n0; { x.n0 }")
  discard <| check (← reopen (← capture src tmp)) .indeterminate ["INPUT_LIMIT"]

private def testFailures (tmp : System.FilePath) : IO Unit := do
  let src := tmp / "sources"
  IO.FS.createDir src
  let path := src / "Cases.pdl"
  IO.FS.writeFile path "module Positive;
    fn negate(b:Bool) -> Bool ensures inverse: result = not b; {if b then false else true}
    fn roundTrip(x:I32,y:I32) -> I32
      requires low: as_int(x)+as_int(y) >= as_int(-2147483648);
      requires high: as_int(x)+as_int(y) <= as_int(2147483647);
      ensures restore: result=x;
    {bind sum=x+y; sum-y}"
  discard <| check (← reopen (← capture src tmp)) .proved ["Positive::negate", "Positive::roundTrip"]
  let text := "module Cases;
    fn weak(a:I32,b:I32) -> I32 ensures upper: result>=a and result>=b; {2147483647}
    fn empty(x:I32) -> I32 requires none: x < 0 and x >= 0; {x}
    fn impossible(x:I32) -> I32 ensures low: result < x; ensures high: result >= x; {x}
    fn broken(x:I32) -> I32 ensures same: result = x; {99}
    fn unsafe(x:I32) -> I32 ensures same: result = x; {x + 1 - 1}
    fn limited(x:I32) -> I32 requires pos: x>0; ensures same: result=x; {x}
    fn caller(x:I32) -> I32 ensures same: result=x; {limited(x)}
    fn notDefined() -> I32 ensures bound: result + 1 > 0; {0}
    fn badPre(x:I32) -> I32 requires range: 2147483647 + 1 > x; {x}
    fn refuse(x:I32) -> Result<I32,No> ensures yes: result=ok(x); {error(No)}
    fn reasons() -> Result<Bool,Lost,Busy>
      ensures fail: result=error(Lost) or result=error(Busy); {error(Lost)}"
  IO.FS.writeFile path text
  let pkg ← capture src tmp
  let c ← check (← reopen pkg) .refuted [
    "weak [upper] domain=INHABITED execution=PROVED defined=PROVED unique=REFUTED",
    "EMPTY_DOMAIN", "CONTRADICTORY_POST", "x=2147483647", "UNDEFINED_POST", "UNDEFINED_PRE",
    "error(Lost)", "error(Busy)"]
  let report ← checked (replay (← reopen pkg) c)
  for (tag, owner, clause) in [
    ("POSTCONDITION", "Cases::broken", some "same"), ("OVERFLOW", "Cases::unsafe", none),
    ("PRECONDITION", "Cases::limited", some "pos"), ("POSTCONDITION", "Cases::refuse", some "yes")
  ] do
    unless report.findings.any (fun f => f.issue.tag == tag && f.issue.owner == some owner &&
        f.issue.clause.map (·.text) == clause && f.witness.any (!·.allowed.isEmpty)) do
      throw <| IO.userError s!"Diagnostic ou issue alternative absente : {tag} {owner}"
  let cert := tmp / "cases.pcert"
  IO.FS.writeBinFile cert c.encode.toUTF8
  IO.FS.writeFile path (text.replace "{99}" "{x}")
  reject "STALE" (checked (verify pkg cert src))
  IO.FS.writeFile path text
  IO.FS.writeFile cert "solver/1 success"
  reject "CERT_REJECTED" (checked (verify pkg cert src))
  -- The rational relaxation alone cannot prove integer infeasibility here.
  IO.FS.writeFile path "module Half; fn f(x:I32) -> I32
    requires half: as_int(x)+as_int(x)=as_int(1); ensures id: result=x; {x}"
  discard <| check (← reopen (← capture src tmp)) .indeterminate ["domain=INDETERMINATE", "NO_DERIVATION"]

/-- The raw tree that the reader compares a typed one with: no type, and short names. -/
private partial def untyped : K → Raw
  | .node t _ op args =>
    let short := match op with
      | .ref "m::c" => .ref "c"
      | .call "m::g" => .call "g"
      | op => op
    .node t () short (args.map untyped)

/-- Hand-made snapshots (issue #193): the parser cannot write a local named `m::c`, which hides the
constant `c` of module `m`. The reader types `c` as that constant, while the model and the
evaluator give it the value of the local. -/
private def testHidingLocal : IO Unit := do
  let tk : String → Token := fun text => {file := "m", line := 1, column := 1, text}
  let node : String → Ty → Op → List K → K := fun text ty op args => .node (tk text) ty op args
  let decl : String → Bool → List (Token × Ty) → Ty → K → Decl Ty := fun name constant params ty body =>
    ⟨tk name, constant, params, ty, [], body⟩
  let c := decl "c" true [] .i32 (node "1" .i32 (.number 1) [])
  let read := node "c" .i32 (.ref "m::c") []
  let accepts := fun (decls : List (Decl Ty)) =>
    let raw := decls.map fun d => (⟨d.name, d.constant, d.params, d.output, [], untyped d.body⟩ : Decl Unit)
    let full := decls.map fun d => {d with name := {d.name with text := "m::" ++ d.name.text}}
    Reader.validate ⟨"", ⟨"", []⟩, [⟨tk "m", [], raw, [], []⟩], ⟨full, [("m::c", .num 1)], [], []⟩⟩
  -- A local of the type of `c`, and one of another type, as a parameter, a `bind` and a `case`.
  let values : List (Ty × K) :=
    [(.i32, node "7" .i32 (.number 7) []), (.bool, node "true" .bool (.boolean true) [])]
  for (ty, value) in values do
    let result := Ty.outcome ty ["No"]
    let output := Ty.outcome .i32 ["No"]
    let g := decl "g" false [] result (node "ok" result .success [value])
    let hidden : List (String → List (Decl Ty)) := [
      fun name => [c, decl "f" false [(tk name, ty)] .i32 read],
      fun name => [c, decl "f" false [] .i32 (node name .i32 (.bind name) [value, read])],
      fun name => [c, g, decl "f" false [] output (node name output (.cases name ["No"]) [
        node "g" result (.call "m::g") [], node "ok" output .success [read],
        node "error" output (.failure "No") []])]]
    for snapshot in hidden do
      -- The same snapshot with a name that hides nothing is accepted.
      IO.ofExcept (accepts (snapshot "d"))
      reject "READER_MISMATCH" (IO.ofExcept (accepts (snapshot "m::c")))

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testHidingLocal
  testCertificates tmp
  testRecordReader tmp
  testFailures tmp
  IO.println "Pendula 1E : preuves K/2, témoins, refus et indéterminations conformes"
