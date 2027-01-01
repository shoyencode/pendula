import Pendula.Proof.Search
import Pendula.Proof.Replay
import Pendula.PilotCommand

-- Issue #66: both checkers accept a certificate that splits cases, and refuse a false or altered
-- one. Nothing produces splits yet, so the test builds them itself.
open System Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Pilot

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"TestSplitCertificates: {what}"

/-! ### An untrusted search, enough for these programs -/

private def conj (path : List Row) : Formula :=
  path.foldr (fun r a => .both (.test r) a) (.lit true)

private def weightsOf (width : Nat) (path : List Row) : Option (List Nat) :=
  match Search.solve width (conj path) with
  | .closed [ns] => some ns
  | _ => none

-- `more` splits once again where the path is already contradictory: another valid split.
private def build (width : Nat) (more : Bool) : Nat → List Row → Formula → Split
  | 0, _, _ => .leaf
  | fuel+1, path, f =>
    let closed := (weightsOf width path).isSome
    if Split.lit? f == some false || (closed && !more) then .leaf else
    match Split.first f with
    | none => .leaf
    | some r =>
      let more := more && !closed
      .node (build width more fuel (r :: path) (Split.subst r true f))
        (build width more fuel (r.flip :: path) (Split.subst r false f))

private def splitOf (width : Nat) (q : Formula) (more := false) : IO Evidence := do
  let tree := build width more 64 [] q
  let some paths := Split.paths [] q tree | throw <| IO.userError "split: no paths"
  let some weights := paths.mapM (weightsOf width) | throw <| IO.userError "split: an open path"
  return .split tree weights

/-! ### Both checkers, on a certificate -/

private def outcome (action : Control Report) : IO String := do
  match ← action.run with
  | .ok report => return report.verdict.label
  | .error failure =>
    return if failure.issue.tag == "CERT_REJECTED" then failure.issue.detail else failure.issue.tag

private def official (f : Frozen) (c : Certificate) : IO String := outcome (replay f c)

private def second (f : Frozen) (c : Certificate) : IO String :=
  outcome (replayWith (preparePilot pilotUnit) f c)

-- `a` and `b` are the reasons of the official checker and of K/2.
private def both (label : String) (f : Frozen) (c : Certificate) (a b : String) : IO Unit := do
  let x ← official f c
  let y ← second f c
  check (x.startsWith a && y.startsWith b) s!"{label}: {x} / {y}, expected {a} / {b}"

private def certificate (f : Frozen) (records : List Record) : IO Certificate := do
  return ⟨certificateFormat (formatFor f) records, f.id, ← sha256 f.unit.render, records⟩

private def capture (tmp : FilePath) (name source : String) : IO Frozen := do
  let root := tmp / name
  IO.FS.createDir root
  IO.FS.writeFile (root / "M.pdl") source
  IO.FS.createDirAll (tmp / "pds")
  let .ok (_, f) ← captureFrozen root.toString (tmp / "pds").toString
    | throw <| IO.userError s!"{name}: capture"
  return f

private def only (f : Frozen) : IO Obligation := do
  let [o] ← IO.ofExcept (obligations f) | throw <| IO.userError "one function expected"
  return o

-- Nine conditions of two cases each: 512 branches, so the checkers of `closed` stop at 256.
private def conditions : String :=
  " and ".intercalate ((List.range 9).map fun i => s!"(x<{i} or x>{i})")

private def program (body : String) : String :=
  s!"module M; fn f(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{{body}}"

-- The input 100, which satisfies the precondition. The slots of the results stay at zero.
private def input (o : Obligation) : Assignment := (2147483648 + 100) :: List.replicate (o.slots - 1) 0

private def proofs (o : Obligation) (more := false) : IO Record := do
  return {
    name := o.decl.name.text, domain := .witness (input o)
    violation := ← splitOf o.slots o.model.violation more
    undefinedPost := ← splitOf o.slots o.model.undefinedPost more
    ambiguous := ← splitOf o.slots o.model.ambiguous more, alternative := none }

-- A chain of `n` nodes: more than the formulas here can follow.
private def comb : Nat → Split
  | 0 => .leaf
  | n+1 => .node (comb n) .leaf

private def nodes : Split → Nat
  | .leaf => 1
  | .node yes no => nodes yes + nodes no + 1

-- The shape of a split as a certificate writes it, and the count of the work it asks for.
private def testShape : IO Unit := do
  let s := Split.node (.node .leaf .leaf) .leaf
  check (String.ofList (s.code []) == "NNLLL") "the shape of a split"
  check ((Split.ofCode "NNLLL").map (·.code []) == some (s.code [])) "a shape read back"
  for broken in ["", "N", "NL", "NNLLLL", "NNXLL", String.ofList ((comb 5000).code [])] do
    check (Split.ofCode broken).isNone s!"a broken shape of {broken.length} characters is read"
  let test := fun (n : Nat) => Formula.test ⟨.var 0, .const n⟩
  let q := Formula.either (test 0) (.either (test 1) (test 2))
  let two := Split.node .leaf (.node .leaf .leaf)
  -- 5 nodes for the first split, then 3 for the second.
  check (splitWork two q 8 == some 0 && (splitWork two q 7).isNone) "count of the work"

private def testProgram (tmp : FilePath) : IO Unit := do
  let good ← capture tmp "good" (program "x")
  let o ← only good
  -- Without a split this program stays open.
  let (_, reasons) := Search.recordWithReasons o
  check (reasons.contains ("execution", "BRANCH_LIMIT")) "the program closes without a split"
  let record ← proofs o
  let honest ← certificate good [record]
  check (honest.format == formatVersion ++ ":splits") "format of a certificate with a split"
  -- Through the file, in the format of its own.
  let decoded ← IO.ofExcept (Certificate.decode honest.encode (some formatVersion))
  check (decoded.encode == honest.encode) "the file changes a split"
  both "a true split" good decoded "PROVED" "PROVED"
  let .ok report ← (replay good decoded).run | throw <| IO.userError "report"
  check (report.functions.all fun f => f.goals.all fun g =>
    g.status == (if g.id == "domain" then "INHABITED" else "PROVED")) "status of a split goal"
  let longer ← proofs o true
  check ((← certificate good [longer]).encode != honest.encode) "the other split is the same"
  both "another valid split" good (← certificate good [longer]) "PROVED" "PROVED"

  let .split tree weights := record.violation | throw <| IO.userError "no split"
  let forged := fun (label : String) (e : Evidence) (a b : String) => do
    both label good (← certificate good [{record with violation := e}]) a b
  forged "wrong weights" (.split tree (weights.map (·.map fun _ => 0)))
    "KERNEL_TERM" "K2_PILOT_CLOSURE"
  forged "a missing path" (.split tree weights.dropLast) "WEIGHTS_SHAPE" "WEIGHTS_SHAPE"
  let .node yes no := tree | throw <| IO.userError "no node"
  -- One side of the first node is not split further any more.
  let cut := if nodes yes > 1 then Split.node .leaf no else .node yes .leaf
  check (cut.code [] != tree.code []) "no side to cut"
  forged "a missing side" (.split cut weights) "WEIGHTS_SHAPE" "WEIGHTS_SHAPE"
  forged "no split" (.split .leaf weights) "WEIGHTS_SHAPE" "WEIGHTS_SHAPE"
  forged "a split past the last inequality" (.split (comb 100) weights) "SPLIT_SHAPE" "SPLIT_SHAPE"
  forged "too many copies" (.split tree (weights.map (·.map (· * 300))))
    "WEIGHTS_SHAPE" "WEIGHTS_SHAPE"

  -- The budget of nodes: one tree over it, then trees that only pass it together.
  forged "a tree over the budget" (.split (comb 5000) weights) "BRANCH_LIMIT" "BRANCH_LIMIT"
  let large := Evidence.split (comb 2000) []
  check (nodes (comb 2000) ≤ maxTreeNodes && 3 * nodes (comb 2000) > maxTreeNodes) "size of the combs"
  forged "one large tree" large "SPLIT_SHAPE" "SPLIT_SHAPE"
  both "trees over the budget together" good (← certificate good
    [{record with violation := large, undefinedPost := large, ambiguous := large}])
    "BRANCH_LIMIT" "BRANCH_LIMIT"

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testShape
  testProgram tmp
  IO.println "split certificates: OK"
