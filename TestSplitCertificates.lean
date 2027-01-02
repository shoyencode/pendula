import Pendula.Proof.Search
import Pendula.Proof.Replay
import Pendula.Proof.Comparison
import Pendula.PilotCommand
import Pendula.PilotSoundness

-- Issue #66: both checkers accept a certificate that splits cases, and refuse a false or altered
-- one; the test builds these itself. Issue #67: the search produces them, for a goal over the
-- limits of `closed` only.
open System Lean Elab Term Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Pilot

local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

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
  check (!o.model.violation.bounded) "the program closes without a split"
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

  -- The file: a split under the plain format, the split format without a split, a broken tree.
  let plain := {honest with format := formatVersion}
  both "a split under the plain format" good plain "SNAPSHOT_OR_PROFILE" "SNAPSHOT_OR_PROFILE"
  check (!(Certificate.decode plain.encode (some formatVersion)).isOk) "plain format decoded"
  let unsplit ← certificate good [{record with
    violation := .unknown, undefinedPost := .unknown, ambiguous := .unknown}]
  let claimed := {unsplit with format := formatVersion ++ ":splits"}
  both "the split format without a split" good claimed "SNAPSHOT_OR_PROFILE" "SNAPSHOT_OR_PROFILE"
  check (!(Certificate.decode claimed.encode (some formatVersion)).isOk) "split format decoded"
  let code := String.ofList (tree.code [])
  for broken in ["", "N", "NL", code ++ "L", code.replace "L" "X",
      String.ofList ((comb 5000).code [])] do
    let text := honest.encode.replace s!"\"{code}\"" s!"\"{broken}\""
    check (text != honest.encode && !(Certificate.decode text (some formatVersion)).isOk)
      s!"a broken tree of {broken.length} characters is read"

  -- The proof of the true program says nothing about a false one.
  let bad ← capture tmp "bad" (program "99")
  -- The same tree, with weights of the right shape for the paths of the false program.
  let b ← only bad
  let some paths := Split.paths [] b.model.violation tree | throw <| IO.userError "no paths"
  let fitted := paths.map fun p => (weightsOf b.slots p).getD (p.map fun _ => 1)
  both "a split for a false program" bad
    (← certificate bad [{record with violation := .split tree fitted}])
    "KERNEL_TERM" "K2_PILOT_CLOSURE"

  -- A function that was not built: none of its goals can be split.
  let env ← Kernel.environment
  let pilot ← preparePilot pilotUnit
  let marked := {o with sites := #[Obligation.overBudgetSite]}
  for (label, subject) in [("marked", marked), ("stand-in", {marked with model := .refused})] do
    for checker in [Kernel.replay env, pilot] do
      match ← (confirmWith checker good.unit subject record).run with
      | .ok _ => throw <| IO.userError s!"{label}: a split of a function not built is accepted"
      | .error failure => check (failure.issue.tag == "BRANCH_LIMIT") s!"{label}: {failure.issue.tag}"

  -- `diff` and `mutations` submit a split, or refuse it: they never skip it.
  let q := o.model.violation
  let checks ← Pendula.PilotCommand.pilotChecks pilotUnit
  for checker in [Kernel.compareEvidence env, checks.2] do
    let answer := fun (e : Evidence) => do
      match ← (checker o.slots q e).run with
      | .ok () => return "accepted"
      | .error failure =>
        return if failure.issue.tag == "CERT_REJECTED" then "rejected" else failure.issue.tag
    check ((← answer record.violation) == "accepted") "a true split in a comparison"
    check ((← answer (.split tree (weights.map (·.map fun _ => 0)))) == "rejected")
      "a false split in a comparison"
    check ((← answer (.split (comb 5000) weights)) == "BRANCH_LIMIT") "budget in a comparison"
  let verdict := comparison_private% prerequisiteVerdict
  check (verdict record == .proved) "split prerequisites of a comparison"
  check (verdict {record with domain := record.violation} == .refuted) "split of an empty domain"

-- K/2 accepts no split over that work: proven, as walking one that large takes a while.
example (unit : UnitK) (remaining : IO.Ref Budget) (label : String) (q : Formula) (width : Nat)
    (tree : Split) (weights : Formula.Weights) (out : Unit)
    (ran : Returns (pilotEvidence unit remaining label q width (.split tree weights)) out) :
    (splitWork tree q maxSplitWork).isSome = true := by
  unfold pilotEvidence at ran
  dsimp only at ran
  split at ran
  · rename_i within
    simp only [Bool.and_eq_true] at within
    exact within.2
  · obtain ⟨_, bad, _⟩ := Returns.of_bind ran
    exact (Returns.of_throw bad).elim

-- The work of a split is bounded apart from its nodes: each one walks the formula.
private def testWork (tmp : FilePath) : IO Unit := do
  -- A large formula behind two long "or"s, whose inequalities leave it whole, and a small
  -- certificate. The official checker runs compiled here: interpreted, reaching the bound
  -- takes seconds.
  let either := fun (x : Nat) =>
    " or ".intercalate ((List.range 20).map fun i => s!"x{x} <= {i}")
  let chain := " ".intercalate ((List.range 38).map fun i => s!"if x0 <= {i} then true else")
  let big ← capture tmp "big" s!"module M; record Wide \{ a:I32, b:I32, c:I32, d:I32 }
    fn f(x0:I32, x1:I32, x2:I32) -> Wide requires one: {either 1}; requires two: {either 2};
    ensures all: ({chain} true); \{ Wide \{ a:x0, b:x1, c:x2, d:x0 } }"
  let o ← only big
  -- The bounds of the 3 inputs, whose other side is empty, then the second "or" below each
  -- inequality of the first.
  let along := fun (yes : Split) => (List.range 20).foldl (fun no _ => Split.node yes no) .leaf
  let tree := (List.range 3).foldl (fun s _ => Split.node s .leaf)
    (along ((List.range 20).foldl (fun no _ => Split.node .leaf no) .leaf))
  let c ← certificate big [{
    name := o.decl.name.text, domain := .unknown, violation := .unknown, undefinedPost := .unknown
    ambiguous := .split tree [], alternative := none }]
  let cert := tmp / "big.pcert"
  IO.FS.writeFile cert c.encode
  let out ← IO.Process.output {
    cmd := ".lake/build/bin/pendula"
    args := #["verify", (tmp / "pds" / s!"{big.id}.pds").toString, cert.toString, (tmp / "big").toString] }
  check (out.exitCode == 2 && (out.stdout ++ out.stderr).contains "(BRANCH_LIMIT)")
    s!"work: exit {out.exitCode} {out.stdout}{out.stderr}"

-- An empty domain, and an input for which no result is permitted.
private def testRefutations (tmp : FilePath) : IO Unit := do
  let empty ← capture tmp "empty"
    "module M; fn f(x:I32) -> I32 requires r: x<0 and x>0; ensures same: result=x; {x}"
  let o ← only empty
  let c ← certificate empty [{
    name := o.decl.name.text, domain := ← splitOf o.slots o.model.domain
    violation := .unknown, undefinedPost := .unknown, ambiguous := .unknown, alternative := none }]
  both "empty domain" empty c "REFUTED" "REFUTED"
  let never ← capture tmp "never"
    "module M; fn f(x:I32) -> I32 ensures a: result<x; ensures b: result>x; {x}"
  let o ← only never
  let record := Search.record o
  let some goal := o.alternative record.violation | throw <| IO.userError "no counterexample"
  let c ← certificate never [{record with alternative := some (← splitOf o.slots goal)}]
  both "no permitted result" never c "REFUTED" "REFUTED"
  let .ok report ← (replay never c).run | throw <| IO.userError "report"
  check (report.functions.all fun f =>
    f.goals.any (fun g => g.id == "alternative" && g.status == "IMPOSSIBLE") &&
    f.diagnostics.any (fun d => d.issue.tag == "CONTRADICTORY_POST" || d.issue.tag == "NO_RESULT"))
    "a split alternative is not reported as impossible"

/-! ### The search (issue 67) -/

private def many (n : Nat) : String :=
  " ".intercalate ((List.range n).map fun i => s!"requires r{i}: x<{2*i} or x>{2*i};")

private def excluded (n : Nat) (name body : String) : String :=
  s!"fn {name}(x:I32) -> I32 {many n} ensures same: result=x; \{{body}}"

private def testSearch (tmp : FilePath) : IO Unit := do
  -- Proved, and refuted with a counterexample, over the limits of `closed`.
  let good ← capture tmp "found" (program "x")
  let c ← Search.generate good
  check (c.records.any Record.hasSplit && c.format == formatVersion ++ ":splits")
    "the search does not split a goal over the limits"
  both "the search's splits" good c "PROVED" "PROVED"
  let bad ← capture tmp "wrong" (program "99")
  let c ← Search.generate bad
  check (c.records.any fun r => r.violation matches .witness _)
    "no counterexample over the limits"
  both "a counterexample over the limits" bad c "REFUTED" "REFUTED"
  -- A domain that is empty, over the limits.
  let empty ← capture tmp "none"
    s!"module M; fn f(x:I32) -> I32 requires r: {conditions} and x<0 and x>0; ensures same: result=x; \{x}"
  check (!(← only empty).model.domain.bounded) "the empty domain is within the limits"
  let c ← Search.generate empty
  check (c.records.any fun r => r.domain matches .split ..) "no split of an empty domain"
  both "an empty domain over the limits" empty c "REFUTED" "REFUTED"
  -- A goal within the limits is closed as before.
  let small ← capture tmp "small" "module M; fn f(x:I32) -> I32 ensures same: result=x; {x}"
  let c ← Search.generate small
  check (!c.records.any Record.hasSplit && c.format == formatVersion) "a split within the limits"

-- The splits of all the goals of a function share the bounds of the search.
private def testBounds (tmp : FilePath) : IO Unit := do
  let f ← capture tmp "bounds" s!"module M; {excluded 35 "big" "x"}"
  let (record, reasons) := Search.recordWithReasons (← only f)
  check (record.violation.isSplit && reasons == [("unique", "BRANCH_LIMIT")])
    "the splits of a function are not bounded together"
  -- A large formula behind two inequalities: two nodes walk it twice.
  let test := fun (a b : Nat) => Formula.test ⟨.const a, .add (.var 0) (.const b)⟩
  let large := fun (depth : Nat) =>
    (List.range depth).foldl (fun f _ => Formula.both f f) (test 0 0)
  let goal := fun (depth : Nat) =>
    Formula.both (.test ⟨.var 0, .const 0⟩) (.both (test 1 0) (large depth))
  check (Search.search 1 (goal 18)).1.isSplit "a split within the work of the search"
  check ((Search.search 1 (goal 20)).2 == some "BRANCH_LIMIT") "the work of a search is not bounded"

-- The eliminations of one search are bounded too, with or without a split: a path that does not
-- close costs one and takes nothing else from the room (issue 167).
private def testElimination (tmp : FilePath) : IO Unit := do
  let big ← only (← capture tmp "costly" s!"module M; {excluded 12 "big" "x"}")
  let search := fun (room : Search.Room) => Search.search big.slots big.model.violation room
  check ((search {}).1.isSplit && (search {elimination := 0}).2 == some "BRANCH_LIMIT")
    "the eliminations of a split search are not bounded"
  let small ← only (← capture tmp "cheap" "module M; fn f(x:I32) -> I32 ensures same: result=x; {x}")
  let search := fun (room : Search.Room) => Search.search small.slots small.model.violation room
  check ((search {}).1.isClosed && (search {elimination := 0}).2 == some "ELIMINATION_LIMIT")
    "the eliminations of a search without a split are not bounded"

-- A bound of 25,000,000 on eliminations took a proof from the first function and a counterexample from
-- the second (issue 167, review). Each has seven conditions `a + b + c != d + e + f` over its inputs.
private def summed (inputs : Nat) (sums : List (List Nat)) (body : String) : String :=
  let params := ",".intercalate ((List.range inputs).map fun i => s!"x{i}:I32")
  let sum := fun (xs : List Nat) => "+".intercalate (xs.map fun i => s!"as_int(x{i})")
  let conditions := sums.mapIdx fun j xs => s!"requires r{j}: {sum (xs.take 3)} != {sum (xs.drop 3)};"
  s!"module M; fn f({params}) -> Bool {" ".intercalate conditions} ensures a: result=true; \{{body}}"

private def testKeptAnswers (tmp : FilePath) : IO Unit := do
  let proved ← only (← capture tmp "kept14" (summed 14 [[1, 11, 7, 1, 10, 9], [3, 6, 0, 8, 10, 1], [7, 4, 3, 10, 2, 11], [11, 4, 13, 11, 9, 3], [10, 13, 5, 8, 11, 4], [10, 3, 6, 5, 10, 0], [5, 10, 2, 4, 0, 13]] "true"))
  check (Search.search proved.slots proved.model.ambiguous).1.isSplit "a proof is lost"
  -- `false` on inputs that are equal in pairs.
  let pairs := " and ".intercalate ((List.range 14).map fun i => s!"x{2*i}=x{2*i+1}")
  let wrong ← only (← capture tmp "pairs28"
    (summed 28 [[17, 0, 22, 21, 18, 11], [1, 24, 8, 20, 17, 0], [1, 12, 21, 8, 12, 17], [14, 23, 3, 6, 23, 27], [15, 8, 10, 1, 27, 19], [0, 17, 27, 16, 24, 4], [11, 21, 22, 0, 21, 11]] s!"not ({pairs} and x1>x2 and x3>x4)"))
  check ((Search.search wrong.slots wrong.model.violation).1 matches .witness _)
    "a counterexample is lost"

-- A price ladder of `steps` on `y`, with `n` excluded values of `x`: its split is within the
-- bounds of the search and over the kernel limit of the official checker (issue 67, review).
private def ladder (n steps : Nat) : String :=
  let chain := (List.range steps).foldr
    (fun i rest => s!"if y<{10*i} then {i} else {rest}") (toString steps)
  s!"fn f(x:I32,y:I32) -> I32 {many n} ensures same: result=({chain}); \{{chain}}"

private def bad : String := "fn bad(x:I32) -> I32 ensures same: result=x; {99}"

private def verdicts (action : Control Report) : IO (List String) := do
  let .ok report ← action.run | return ["the run ended"]
  return report.functions.map (·.verdict.label)

-- What `prove` writes, as the official checker reads it.
private def proved (f : Frozen) (bytes : Nat := maxCertificateBytes)
    (allocations : Nat := maxRunAllocations) : IO (List String) := do
  let .ok c ← (Pendula.Proof.generate f bytes allocations).run
    | throw <| IO.userError "no certificate"
  verdicts (replay f c)

private def testHeavy (tmp : FilePath) : IO Unit := do
  let f ← capture tmp "heavy" s!"module M; {ladder 16 6} {bad}"
  let [big, _] ← IO.ofExcept (obligations f) | throw <| IO.userError "two functions expected"
  check (Search.record big).hasSplit "the search no longer splits the heavy function"
  check ((← proved f) == ["INDETERMINATE", "REFUTED"]) "a heavy function hides the other one"

-- The file and the run have limits too: the splits that would pass them are left out.
private def testRoom (tmp : FilePath) : IO Unit := do
  let fn := fun (name : String) =>
    s!"fn {name}(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{x}"
  let f ← capture tmp "room" s!"module M; {fn "a"} {fn "b"} {bad}"
  check ((← proved f) == ["PROVED", "PROVED", "REFUTED"]) "splits within the limits"
  let whole ← IO.ofExcept ((← (Pendula.Proof.generate f).run).mapError (·.issue.tag))
  -- Room for the splits of one function only.
  check ((← proved f (whole.encode.utf8ByteSize - 100)) ==
    ["PROVED", "INDETERMINATE", "REFUTED"]) "splits past the size of a certificate"
  check ((← proved f maxCertificateBytes 0) ==
    ["INDETERMINATE", "INDETERMINATE", "REFUTED"]) "splits past the allocations of a run"

-- A split that is thrown away costs its check: past `maxDiscardedWork`, `prove` tries no other
-- (issue 143). The counterexamples are still looked for.
private def testDiscarded (tmp : FilePath) : IO Unit := do
  -- Of the three after it, only `small` could have been proved: `wrong` is refuted, and a goal of
  -- `big` is over the bounds of the search in any folder.
  let wrong := s!"fn wrong(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{99}"
  let f ← capture tmp "discarded"
    s!"module M; {ladder 16 6} {wrong} {excluded 35 "big" "x"} {excluded 9 "small" "x"} {bad}"
  let .ok (c, untried) ← (Pendula.Proof.generateNoting f (discards := 1)).run
    | throw <| IO.userError "no certificate"
  check ((← verdicts (replay f c)) ==
    ["INDETERMINATE", "REFUTED", "INDETERMINATE", "INDETERMINATE", "REFUTED"])
    "a split is tried after too much work was thrown away"
  let .ok report ← (replay f c).run | throw <| IO.userError "no report"
  let named := (Pendula.Proof.nameUntried untried report).functions.map fun r =>
    r.diagnostics.any (·.reason == some "SPLIT_BUDGET")
  check (named == [false, false, false, true, false])
    "the bound is not named on exactly the function that it keeps from a proof"

-- Splits that no longer fit in the run are thrown away at little cost each: nine of them must not
-- keep a smaller one, which fits, from being tried (issue 143, review).
private def testFull (tmp : FilePath) : IO Unit := do
  let large := " ".intercalate ((List.range 9).map fun i => excluded 12 s!"large{i}" "x")
  let f ← capture tmp "full" s!"module M; {large} {excluded 9 "small" "x"}"
  check ((← proved f maxCertificateBytes 9000000) ==
    List.replicate 9 "INDETERMINATE" ++ ["PROVED"]) "a small split that fits is not tried"

-- Giving up splits takes no counterexample, from the function itself or from another one.
private def testKept (tmp : FilePath) : IO Unit := do
  let chain := " ".intercalate ((List.range 16).map fun _ => "if b then true else")
  let free := s!"fn w(x:I32, b:Bool) -> Result<I32, E1> ensures a: {chain} true; \{ok(x)}"
  let f ← capture tmp "kept" s!"module M; {free} {excluded 12 "good" "x"}"
  check ((← proved f) == ["REFUTED", "PROVED"]) "a counterexample is lost beside a split"
  check ((← proved f maxCertificateBytes 0) == ["INDETERMINATE", "INDETERMINATE"])
    "something is added past the allocations of a run"
  -- The same when the whole comparison is done again.
  let g ← capture tmp "compared" s!"module M; fn a(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{99}"
  let checks : IO Comparison.Checks := pure (fun _ r => do
    if r.hasSplit then block "KERNEL_STEPS"
    return false, fun _ _ _ => pure ())
  check ((← verdicts (Comparison.fitted fun attempt =>
    Comparison.analyzeWith checks g g false attempt)) == ["REFUTED"])
    "a counterexample is lost in a comparison"

-- The two steps in between: `prove` adds a counterexample where the splits do not fit, and a
-- run over its limit is done again without splits before the search is given up.
private def testBetween (tmp : FilePath) : IO Unit := do
  let wrong := s!"fn a(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{99}"
  let f ← capture tmp "between" s!"module M; {wrong}"
  let o ← only f
  let lighter := (Search.recordWithReasons o Search.noSplits).1
  check ((lighter.violation matches .witness _) && (Search.record o).hasSplit)
    "the function no longer has both a counterexample and a split"
  -- Room for the counterexample, not for the splits beside it.
  let room := (← certificate f [lighter]).encode.utf8ByteSize + ":splits".length
  check ((← proved f room) == ["REFUTED"]) "a counterexample waits for the splits"
  let split := s!"fn b(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{x}"
  let g ← capture tmp "again-run" s!"module M; {wrong} {split}"
  -- Once a split has been checked, the run is over its limit.
  let seen ← IO.mkRef false
  let checks : IO Comparison.Checks := do
    seen.set false
    return (fun _ r => do
      if r.hasSplit then seen.set true
      if ← seen.get then block "KERNEL_STEPS"
      return false, fun _ _ _ => pure ())
  check ((← verdicts (Comparison.fitted fun attempt =>
    Comparison.analyzeWith checks g g false attempt)) == ["REFUTED", "INDETERMINATE"])
    "a counterexample is lost when the run is done again"

-- `diff` and `mutations` compare again without splits what a kernel limit ended. The checks
-- here stop where the test wants them to.
private def testAgain (tmp : FilePath) : IO Unit := do
  let split := fun (name : String) =>
    s!"fn {name}(x:I32) -> I32 requires r: {conditions}; ensures same: result=x; \{x}"
  let f ← capture tmp "again" s!"module M; {excluded 1 "a" "x"} {split "b"} {split "c"}"
  let proves := fun (r : Record) =>
    r.violation.isClosed && r.undefinedPost.isClosed && r.ambiguous.isClosed
  -- `start` runs when the checks are made, once for each run.
  let run := fun (start : IO Unit) (ends : Record → IO Bool) => do
    let checks : IO Comparison.Checks := do
      start
      return (fun _ r => do
        if ← ends r then block "KERNEL_STEPS"
        return proves r, fun _ _ _ => pure ())
    verdicts (Comparison.fitted fun attempt => Comparison.analyzeWith checks f f false attempt)
  -- One function is too heavy with its splits: the others keep theirs.
  check ((← run (pure ()) fun r => pure (r.name == "M::b" && r.hasSplit)) ==
    ["PROVED", "INDETERMINATE", "PROVED"]) "a function over its limit takes from the others"
  -- The run is too heavy once a split has been checked: only a run without any split passes.
  let seen ← IO.mkRef false
  check ((← run (seen.set false) fun r => do
    if r.hasSplit then seen.set true
    seen.get) == ["PROVED", "INDETERMINATE", "INDETERMINATE"]) "a run over its limit is not done again"
  -- A limit that does not come from a split still ends the run.
  check ((← run (pure ()) fun _ => pure true) == ["the run ended"]) "a limit is hidden"

-- The comparisons of one function share that bound too. The checks accept everything here:
-- only what the search leaves open is looked at.
private def testShared (tmp : FilePath) : IO Unit := do
  let f ← capture tmp "shared" s!"module M; {excluded 25 "f" "x"}"
  let o ← only f
  let checks : IO Comparison.Checks := pure (fun _ _ => pure true, fun _ _ _ => pure ())
  let .ok report ← (Comparison.analyzeWith checks f f true).run
    | throw <| IO.userError "comparison"
  let open_ := report.functions.flatMap fun g => g.goals.filter (·.status == "INDETERMINATE")
  check (!open_.isEmpty && open_.all fun g => (Search.search o.slots g.formula).2.isNone)
    "the comparisons of a function do not share a bound"
  check (report.findings.all (·.reason == some "BRANCH_LIMIT")) "reason of a shared bound"

-- The splits of an earlier goal use up the room that a later one shares. Its counterexample is
-- still looked for, with the room that the function started with.
private def testLater (tmp : FilePath) : IO Unit := do
  let f ← capture tmp "later"
    s!"module M; fn f(x:I32) -> I32 {many 35} ensures p: result=x or x<0; \{x}"
  let o ← only f
  check ((Search.recordWithReasons o Search.noSplits).1.ambiguous matches .witness _)
    "the later goal no longer has a counterexample of its own"
  let record := Search.record o
  check (record.violation.isSplit && (record.ambiguous matches .witness _))
    "a counterexample is lost after the split of an earlier goal"
  -- The same between two comparisons. The smaller room stands for a larger function.
  let version := fun (name body : String) => capture tmp name
    s!"module M; fn f(x:I32) -> I32 {many 20} ensures same: result=({body}); \{{body}}"
  let old ← version "older" "x"
  let new ← version "newer" "if x<0 then 0 else x"
  let checks : IO Comparison.Checks := pure (fun _ _ => return false, fun _ _ _ => pure ())
  check ((← verdicts (Comparison.analyzeWith checks old new false fun compare =>
    compare {terms := 14000})) == ["REFUTED"]) "a counterexample is lost after another comparison"

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testShape
  testProgram tmp
  testRefutations tmp
  testWork tmp
  testSearch tmp
  testBounds tmp
  testElimination tmp
  testKeptAnswers tmp
  testHeavy tmp
  testRoom tmp
  testDiscarded tmp
  testFull tmp
  testKept tmp
  testBetween tmp
  testLater tmp
  testAgain tmp
  testShared tmp
  IO.println "split certificates: OK"
