import Pendula.PilotCommand

/-!
K/2's limits. For each call it was 100,000 visits, which refused answers that the official
checker accepts; a call above the new limit is still refused. A counterexample to a formula
too large for the circuit is checked (issue 133), and a function over a limit is the only one
left unchecked.
-/

open Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Pilot

private def large : Nat := 2 ^ 60 - 1

private def answer {α : Type} [ToString α] (work : Work α) : String :=
  match work.run {} with
  | .ok (value, _) => toString value
  | .error reason => reason

private def expect (name got wanted : String) : IO Unit :=
  unless got == wanted do throw <| IO.userError s!"CALL_LIMIT {name}: {got}, expected {wanted}"

-- The widest branch: 96 rows, small numbers. 4294967295 + x + y < x + y is false.
#eval do
  let rows : Formula.Branch := List.replicate 96 ⟨⟨4294967295, [1, 1]⟩, ⟨0, [1, 1]⟩⟩
  expect "96 rows" (answer (closeBranch pilotUnit rows
    (List.replicate 64 4 ++ List.replicate 32 0))) "true"

-- 32 coefficients of 200 bits: a large number that the official checker accepts.
#eval do
  let f : Formula := .test ⟨⟨0, List.replicate 2 (2 ^ 200)⟩, Lin.const 0⟩
  expect "200 bits" (answer (checkWitness pilotUnit f 2 [4294967295, 4294967295])) "false"

-- Still a refusal above the limit, never an answer.
#eval do
  let f : Formula := .test ⟨⟨0, List.replicate maxSlots large⟩, Lin.const 0⟩
  expect "above" (answer (checkWitness pilotUnit f maxSlots
    (List.replicate maxSlots 4294967295))) "EVAL_LIMIT"

/-! ### Formulas larger than the circuit -/

private def yes : Formula := .test ⟨Lin.const 0, Lin.const 1⟩
private def no : Formula := .test ⟨Lin.const 1, Lin.const 0⟩

-- `leaf` on every side, `2 ^ (depth + 1) - 1` nodes.
private def tree (op : Formula → Formula → Formula) (leaf : Formula) : Nat → Formula
  | 0 => leaf
  | n + 1 => op (tree op leaf n) (tree op leaf n)

#eval do
  -- 8,191 nodes go to the circuit, 8,193 and more are walked: the same answers.
  -- Literals keep the test light; one comparison on the side still goes through the program.
  let off := Formula.lit false
  for big in [tree Formula.either off 12, Formula.neg (Formula.neg (tree Formula.either off 12)),
      Formula.either (tree Formula.either off 12) no] do
    for (q, wanted) in [(big, "false"), (Formula.neg big, "true"), (Formula.either big yes, "true"),
        (Formula.both yes big, "false"), (Formula.both (Formula.neg big) (Formula.lit true), "true")] do
      expect "large formula" (answer (checkWitness pilotUnit q 0 [])) wanted
      expect "same as Lean" (toString (q.eval [])) wanted
  -- Deeper than the circuit follows.
  let deep := (List.range 20000).foldl (fun f _ => Formula.either f (Formula.lit false)) yes
  expect "deep formula" (answer (checkWitness pilotUnit deep 0 [])) "true"

/-! ### Whole programs -/

private def capture (tmp : System.FilePath) (name source : String) : IO Frozen := do
  let root := tmp / name
  IO.FS.createDir root
  IO.FS.writeFile (root / "M.pdl") source
  IO.FS.createDirAll (tmp / "pds")
  let .ok (_, f) ← captureFrozen root.toString (tmp / "pds").toString
    | throw <| IO.userError s!"{name}: capture"
  return f

private def certificate (f : Frozen) : IO Certificate := do
  let records := (← IO.ofExcept (obligations f)).map Search.record
  return ⟨certificateFormat (formatFor f) records, f.id, ← sha256 f.unit.render, records⟩

private def verdicts (action : Control Report) : IO String := do
  match ← action.run with
  | .ok report =>
    return String.intercalate " "
      (report.functions.map fun f => s!"{f.decl.name.text}={f.verdict.label}")
  | .error failure => return s!"{failure.issue.tag} {failure.issue.detail}"

-- Eight conditions in one contract: its counterexample has more than 8,192 nodes.
private def wide : String :=
  "fn w(x:I32, b:Bool) -> Result<I32, E1> ensures a: " ++
    String.join (List.replicate 8 "if b then true else ") ++ "true; {ok(x)}"

private def source (body : String) : String :=
  s!"module M; {wide} fn good(x:I32) -> I32 ensures same: result=x; \{x} " ++
    s!"fn bad(x:I32) -> I32 ensures same: result=x; \{{body}}"

private def items (json : Lean.Json) (key : String) : List Lean.Json :=
  ((json.getObjValD key).getArr?.toOption.getD #[]).toList

-- The totals of the coverage block, and how many of each are `INDETERMINATE`.
private def coverage (report : Report) : String :=
  let block := (Pendula.Diagnostics.reportJson {} "verify" report).getObjValD "coverage"
  " ".intercalate <| ["domain_inhabited", "total_correctness", "postconditions_defined", "result_uniqueness"].map fun key =>
    let group := (block.getObjValD "byProperty").getObjValD key
    let open_ := (group.getObjValD "counts").getObjValD "INDETERMINATE"
    s!"{(group.getObjValD "total").compress}/{open_.compress}"

-- The names and reasons of the diagnostics of a run that ended.
private def namesIn (failure : Failure) : String :=
  " ".intercalate <| (items (Pendula.Diagnostics.failureJson {} "verify" failure) "diagnostics").map
    fun d => s!"{(d.getObjValD "function").compress}:{(d.getObjValD "detail").compress}"

-- `w` meets a limit of its own, then the other functions are checked with what `run` has left.
private def ending (met : IO.Ref (List (String × String))) (run : IO.Ref Budget) :
    IO (Obligation → Record → Control Bool) :=
  return fun o r => naming met o.decl.name.text <| budgeted run fun own =>
    if o.decl.name.text == "M::w" then block "K2_PILOT_LIMIT" "EVAL_LIMIT"
    else pilotCheck pilotUnit own o r

-- K/2's own check, except for one function, which meets a limit.
private def limited (name detail : String) : IO (Obligation → Record → Control Bool) := do
  let check ← preparePilot pilotUnit
  let run ← IO.mkRef pilotRunBudget
  return fun o r =>
    if o.decl.name.text == name then budgeted run fun _ => block "K2_PILOT_LIMIT" detail
    else check o r

#eval IO.FS.withTempDir fun tmp => do
  let f ← capture tmp "current" (source "99")
  let c ← certificate f
  expect "large counterexample" (← verdicts (replayWith (preparePilot pilotUnit) f c))
    "M::w=REFUTED M::good=PROVED M::bad=REFUTED"
  -- A limit leaves its function alone open, before or after a failure.
  for name in ["M::w", "M::bad"] do
    let got ← verdicts (replayWith (limited name "EVAL_LIMIT") f c)
    expect name got (("M::w=REFUTED M::good=PROVED M::bad=REFUTED").replace
      s!"{name}=REFUTED" s!"{name}=INDETERMINATE")
  -- Never a proof.
  expect "unchecked" (← verdicts (replayWith (limited "M::good" "EVAL_LIMIT") f c))
    "M::w=REFUTED M::good=INDETERMINATE M::bad=REFUTED"
  -- The end of the budget of the run still ends it.
  expect "run budget" (← verdicts (replayWith (preparePilot pilotUnit {calls := 0}) f c))
    "K2_PILOT_LIMIT PRIMITIVE_CALLS"
  -- The coverage counts the function that was not checked.
  let .ok all ← (replayWith (preparePilot pilotUnit) f c).run | throw <| IO.userError "report"
  expect "coverage" (coverage all) "3/null 3/null 3/null 3/null"
  let .ok partly ← (replayWith (limited "M::good" "EVAL_LIMIT") f c).run
    | throw <| IO.userError "report"
  expect "coverage with one unchecked" (coverage partly) "3/1 3/1 3/1 3/1"
  -- The end of the run names the functions that met a limit, the last one first.
  let run ← IO.mkRef ({} : Budget)
  let met ← IO.mkRef ([] : List (String × String))
  let check ← preparePilot pilotUnit {calls := 0, steps := 0}
  let .error failure ← (replayWith (ending met run) f c).run | throw <| IO.userError "the run goes on"
  expect "names" (namesIn failure) "\"M::good\":\"PRIMITIVE_CALLS\" \"M::w\":\"EVAL_LIMIT\""
  -- A run with no budget at all: only the function where it ran out.
  let .error first ← (replayWith (pure check) f c).run | throw <| IO.userError "the run goes on"
  expect "name" (namesIn first) "\"M::w\":\"PRIMITIVE_CALLS\""
  -- `diff` does the same, function by function. It does not compare uniqueness: `w` is compatible.
  let old ← capture tmp "old" (source "x")
  let checks : IO Comparison.Checks := do
    let (record, evidence) ← Pendula.PilotCommand.pilotChecks pilotUnit
    let run ← IO.mkRef pilotRunBudget
    return (fun o r =>
      if o.decl.name.text == "M::good" then budgeted run fun _ => block "K2_PILOT_LIMIT" "EVAL_LIMIT"
      else record o r, evidence)
  expect "diff" (← verdicts (Comparison.analyzeWith checks old f false))
    "M::w=PROVED M::good=INDETERMINATE M::bad=REFUTED"

/-! ### What a tool reads of an unchecked function -/

-- The VS Code extension's server, which refuses a report whose statuses disagree.
private def editorReads (report : System.FilePath) (snapshot : System.FilePath) : IO String := do
  let read := "import importlib.util, json, pathlib, sys\n" ++
    "spec = importlib.util.spec_from_file_location('lsp', 'tools/editor/pendula_lsp.py')\n" ++
    "lsp = importlib.util.module_from_spec(spec)\n" ++
    "spec.loader.exec_module(lsp)\n" ++
    "path = pathlib.Path(sys.argv[2])\n" ++
    "lsp.validate(json.loads(pathlib.Path(sys.argv[1]).read_text()), path.read_bytes(), path)\n" ++
    "print('read')"
  let out ← IO.Process.output
    {cmd := "python3", args := #["-B", "-c", read, report.toString, snapshot.toString]}
  return if out.exitCode == 0 then out.stdout.trimAscii.toString else out.stderr

#eval IO.FS.withTempDir fun tmp => do
  -- Two correct functions, one of them over a limit.
  let f ← capture tmp "sound" ("module M; fn good(x:I32) -> I32 ensures same: result=x; {x} " ++
    "fn other(x:I32) -> I32 ensures same: result=x; {x}")
  let c ← certificate f
  let .ok report ← (replayWith (limited "M::good" "EVAL_LIMIT") f c).run
    | throw <| IO.userError "report"
  let json := Pendula.Diagnostics.reportJson {} "verify" report
  let statuses := ((json.getObjValD "diagnostics").getArr?.toOption.getD #[]).toList.map
    fun (d : Lean.Json) => (d.getObjValD "status").compress
  expect "diagnostic status" ((json.getObjValD "status").compress ++ " " ++ " ".intercalate statuses)
    "\"INDETERMINATE\" \"INDETERMINATE\""
  IO.FS.writeFile (tmp / "report.json") json.compress
  expect "editor" (← editorReads (tmp / "report.json") (tmp / "pds" / s!"{f.id}.pds")) "read"

/-! ### A refutation found before a limit stays in the report -/

-- One of K/2's checks, of a record or of a comparison, meets a limit from its second call on.
private def second (records : Bool) : IO Comparison.Checks := do
  let (record, evidence) ← Pendula.PilotCommand.pilotChecks pilotUnit
  let run ← IO.mkRef pilotRunBudget
  let calls ← IO.mkRef 0
  let met : Control Unit := budgeted run fun _ => block "K2_PILOT_LIMIT" "EVAL_LIMIT"
  let late : Control Bool := do
    calls.modify (· + 1)
    return (← calls.get) > 1
  let lateRecord := fun (o : Obligation) (r : Record) => do
    if ← late then
      met
    record o r
  let lateEvidence := fun (w : Nat) (q : Formula) (e : Evidence) => do
    if ← late then
      met
    evidence w q e
  return if records then (lateRecord, evidence) else (record, lateEvidence)

private def said (report : Report) : String :=
  "; ".intercalate <| report.functions.map fun f =>
    let goals := f.goals.map fun (g : Goal) => s!"{g.id}={g.status}"
    let tags := f.diagnostics.map fun (d : Finding) => d.issue.tag
    s!"{f.verdict.label} {f.classification.getD "-"} [{" ".intercalate goals}] [{" ".intercalate tags}]"

private def compared (checks : IO Comparison.Checks) (old new : Frozen) (mutation : Bool) : IO Report := do
  let .ok report ← (Comparison.analyzeWith checks old new mutation).run
    | throw <| IO.userError "the run ends"
  return report

#eval IO.FS.withTempDir fun tmp => do
  let program := fun (pre post : String) =>
    s!"module M; fn f(x:I32) -> I32 requires any: {pre}; ensures same: result={post}; \{x}"
  let old ← capture tmp "old" (program "true" "x")
  let narrow ← capture tmp "narrow" (program "x<10" "x")
  let diff ← compared (second false) old narrow false
  expect "diff" (said diff)
    "REFUTED BREAKING [COMP-1=REFUTED COMP-2=INDETERMINATE] [COMP-1 K2_PILOT_LIMIT]"
  -- The comparisons after the limit are not run.
  expect "mutations" (said (← compared (second false) old narrow true))
    ("REFUTED CONTRACT_BREAKING [COMP-1=REFUTED COMP-2=INDETERMINATE REVERSE-1=INDETERMINATE " ++
      "REVERSE-2=INDETERMINATE BEHAVIOR=INDETERMINATE] " ++
      "[COMP-1 K2_PILOT_LIMIT K2_PILOT_LIMIT K2_PILOT_LIMIT K2_PILOT_LIMIT]")
  -- Without a refutation found before it, the limit leaves the function unchecked, as before.
  expect "nothing found" (said (← compared (second false) old old false))
    "INDETERMINATE LIMIT [] [K2_PILOT_LIMIT]"
  -- A refuted old version stays refuted when the check of the new one meets a limit.
  let wrong ← capture tmp "wrong" (program "true" "99")
  let both := said (← compared (second true) wrong old false)
  expect "old version" s!"{both.startsWith "REFUTED PREREQUISITE_REFUTED"} {(both.splitOn "K2_PILOT_LIMIT").length - 1}"
    "true 1"
