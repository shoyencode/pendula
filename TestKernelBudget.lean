import Pendula.Proof.Search
import Pendula.Proof.Replay

-- Issue #65: each function has its own kernel step limit, and the run has one too.
open System Pendula.Proof Pendula.Snapshot

private def functions (n : Nat) : String :=
  "module Many;\n" ++ String.join ((List.range n).map fun i =>
    s!"fn f{i}(a:I32, b:I32) -> I32
  ensures chosen: (a>=b implies result=a) and (a<b implies result=b);
\{ if a>=b then a else b }\n")

private def verifyMany (n : Nat) : IO (Except Failure Report) := IO.FS.withTempDir fun tmp => do
  let root := tmp / "src"
  IO.FS.createDir root
  IO.FS.createDir (tmp / "pds")
  IO.FS.writeFile (root / "Many.pdl") (functions n)
  let .ok (path, frozen) ← captureFrozen root.toString (tmp / "pds").toString
    | throw <| IO.userError "capture"
  let cert := tmp / "many.pcert"
  IO.FS.writeFile cert (← Search.generate frozen).encode
  (verify path cert root).run

private def expectProved (n : Nat) : IO Unit := do
  let .ok report ← verifyMany n | throw <| IO.userError s!"{n} functions: refused"
  unless report.functions.length == n && report.verdict == .proved do
    throw <| IO.userError s!"{n} functions: {report.verdict.label}"

-- Heavier functions, 28 inputs each: `cases` nested branches, so many paths per goal.
private def chain (cases : Nat) : String :=
  String.join ((List.range (cases - 1)).map fun i => s!"if x{i}>=x{i + cases} then x{i + 1} else ") ++
    s!"x{cases}"

private def heavy (count : Nat) (clause body : String) : String :=
  let params := String.intercalate ", " ((List.range 28).map fun j => s!"x{j}:I32")
  "module Heavy;\n" ++ String.join ((List.range count).map fun i =>
    s!"fn f{i}({params}) -> I32\n  ensures e: {clause};\n\{ {body} }\n")

-- The command as users run it, which `npm run check` builds before the tests.
private def cli (args : List String) (code : UInt32) (answer : String) : IO String := do
  let out ← IO.Process.output {cmd := ".lake/build/bin/pendula", args := args.toArray}
  let text := out.stdout ++ out.stderr
  unless out.exitCode == code && text.contains answer do
    throw <| IO.userError s!"{args.take 1}: exit {out.exitCode}, expected {code} and {answer}\n{text}"
  return out.stdout

private def withSources {α : Type} (module source : String)
    (action : String → String → FilePath → IO α) : IO α := IO.FS.withTempDir fun tmp => do
  let root := tmp / "src"
  IO.FS.createDir root
  IO.FS.writeFile (root / s!"{module}.pdl") source
  let snapshot := (← cli ["snapshot", root.toString, tmp.toString] 0 ".pds").trimAscii.toString
  action snapshot root.toString tmp

-- The same proof with each list of weights multiplied as far as `maxCopies` allows:
-- it stays valid, and costs the kernel far more steps.
private def inflate : Evidence → Evidence
  | .closed ws => .closed (ws.map fun ns => ns.map (· * (maxCopies / max ns.sum 1)))
  | other => other

-- One function over its own limit ends the run, far below the run's limit.
private def testFunctionLimit : IO Unit :=
  withSources "Heavy" (heavy 1 s!"result = ({chain 10})" (chain 10)) fun snapshot root tmp => do
    let cert := (tmp / "normal.pcert").toString
    discard <| cli ["prove", snapshot, cert, root] 0 "strict=PROVED"
    let .ok c := Certificate.decode (← IO.FS.readFile cert) | throw <| IO.userError "certificate"
    let records := c.records.map fun r => {r with
      domain := inflate r.domain, violation := inflate r.violation
      undefinedPost := inflate r.undefinedPost, ambiguous := inflate r.ambiguous
      alternative := r.alternative.map inflate}
    let costly := (tmp / "costly.pcert").toString
    IO.FS.writeFile costly {c with records}.encode
    discard <| cli ["verify", snapshot, costly, root] 2 "(KERNEL_STEPS)"

-- The compared goals of these runs need more than `maxKernelSteps` steps together:
-- each one must have its own limit.
private def testComparisonLimits : IO Unit := do
  let source := fun count => heavy count s!"result = ({chain 5}) or result = x27" "x27"
  withSources "Heavy" (source 16) fun snapshot _ _ => do
    discard <| cli ["diff", snapshot, snapshot] 0 ""
  withSources "Heavy" (source 8) fun snapshot root _ => do
    discard <| cli ["mutations", snapshot, root] 0 ""

-- Many small functions, each with its own limit.
private def testManyFunctions : IO Unit :=
  withSources "Many" (functions 200) fun snapshot root tmp => do
    let out ← cli ["prove", snapshot, (tmp / "many.pcert").toString, root, "--format", "json"] 0 "PROVED"
    let .ok report := Lean.Json.parse out | throw <| IO.userError "report"
    let .ok found := report.getObjValD "functions" |>.getArr? | throw <| IO.userError "functions"
    unless found.size == 200 do throw <| IO.userError s!"200 functions: {found.size} in the report"

-- In this process: one run after another, as the run's count must start from zero each time.
private def testRunLimit : IO Unit := do
  -- 600 such functions exceed the run's limit: the whole run ends without a report.
  let .error failure ← verifyMany 600 | throw <| IO.userError "600 functions: no run limit"
  unless failure.issue.tag == "KERNEL_STEPS" do
    throw <| IO.userError s!"600 functions: {failure.issue.tag}"
  expectProved 1

def main : IO Unit := do
  -- The commands are processes of their own, so they run beside the run limit's case:
  -- one after the other, the two take nearly twice as long.
  let commands ← IO.asTask (prio := .dedicated) do
    testFunctionLimit
    testComparisonLimits
    testManyFunctions
  let runLimit ← testRunLimit.toBaseIO
  IO.ofExcept commands.get
  IO.ofExcept runLimit
  IO.println "kernel budget: OK"
