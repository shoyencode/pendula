import Lean.Data.Json

-- Issue #68: the reading limit lets realistic programs through. The verdicts of the nine programs
-- of issue 59 are pinned, with what each intended bug breaks, and the certificate that `prove`
-- writes is accepted by the official checker, which gives the verdict. The compiled command is
-- used, as the search is slow when interpreted: build it first.
open Lean (Json toJson)

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"TestRealisticPrograms: {what}"

private def pendula (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {cmd := ".lake/build/bin/pendula", args}

-- `prove` on a folder of sources: its exit code and its JSON report.
private def prove (tmp root : System.FilePath) (name : String) : IO (UInt32 × Json) := do
  let frozen := tmp / name
  IO.FS.createDir frozen
  let out ← pendula #["snapshot", root.toString, frozen.toString]
  check (out.exitCode == 0) s!"{name}: snapshot\n{out.stdout}{out.stderr}"
  let out ← pendula #["prove", out.stdout.trimAscii.toString, (tmp / s!"{name}.pcert").toString,
    root.toString, "--format", "json"]
  let json ← IO.ofExcept (Json.parse out.stdout)
  return (out.exitCode, json)

private def items (json : Json) (key : String) : List Json :=
  ((json.getObjValD key).getArr?.toOption.getD #[]).toList

private def text (json : Json) (key : String) : String :=
  (json.getObjValD key).getStr?.toOption.getD ""

-- The functions of a report with their verdicts, then what it refutes or leaves open, and why.
private def expect (name : String) (answer : UInt32 × Json) (code : UInt32)
    (functions findings : List (String × String)) : IO Unit := do
  let (actual, json) := answer
  let got := (items json "functions").map fun f => (text f "name", text f "status")
  let why := (items json "diagnostics").map fun d =>
    (text d "kind", (text d "detail"))
  check (actual == code && got == functions && why == findings)
    s!"{name}: exit {actual}, functions {got}, findings {why}\nexpected exit {code}, {functions}, {findings}"

private structure Case where
  name : String
  code : UInt32
  functions : List (String × String)
  findings : List (String × String) := []

private def proved (name : String) (functions : List String) : Case :=
  ⟨name, 0, functions.map (·, "PROVED"), []⟩

private def refuted (name function clause : String) : Case :=
  ⟨name, 1, [(function, "REFUTED")], [("POSTCONDITION", s!"{function}::{clause}")]⟩

private def nine : List Case := [
  proved "p01_shipping_fee" ["Shipping::fee"],
  proved "p04_ticket_category" ["Tickets::price"],
  refuted "p05_loan_boundary" "Loan::decide" "owing",
  proved "p09_rate_limiter" ["Limiter::request"],
  proved "p12_fee_monotonic" ["Monotonic::fee", "Monotonic::heavierNeverCheaper"],
  proved "p13_seat_table" ["Seats::book"],
  refuted "p15_order_states" "Orders::step" "cancel",
  proved "p16_approval_flow" ["Review::approve"],
  -- 1.5 million reading steps: the reader names the function and the whole run stops there.
  ⟨"p19_cart_extras", 2, [], [("SYMBOLIC_LIMIT", "SYMBOLIC_LIMIT")]⟩]

-- Three functions as large as the seat table, in one file: one run checks them all.
private def seats (tmp : System.FilePath) : IO Unit := do
  let source ← IO.FS.readFile "examples-realistic/p13_seat_table/Seats.pdl"
  let [head, body] := source.splitOn "fn book(" | throw <| IO.userError "one function expected"
  let root := tmp / "three"
  IO.FS.createDir root
  IO.FS.writeFile (root / "Seats.pdl")
    (head ++ String.join (["a", "b", "c"].map fun x => s!"fn book{x}({body}"))
  expect "three seat tables" (← prove tmp root "seats") 0
    (["a", "b", "c"].map fun x => (s!"Seats::book{x}", "PROVED")) []

-- A function that the former limit did not read, and whose goals stay open, beside a false one:
-- the run reports both.
private def hidden (tmp : System.FilePath) : IO Unit := do
  let root := tmp / "heavy"
  IO.FS.createDir root
  let chain := String.join ((List.range 600).map fun i => s!"if x={i} then x else ")
  IO.FS.writeFile (root / "M.pdl") (s!"module M;\nfn chain(x:I32) -> I32 ensures same: result=x; \{{chain}x}\n"
    ++ "fn bad(x:I32) -> I32 ensures same: result=x; {0}\n")
  let (code, json) ← prove tmp root "hidden"
  let got := (items json "functions").map fun f => (text f "name", text f "status")
  check (code == 1 && got == [("M::chain", "INDETERMINATE"), ("M::bad", "REFUTED")])
    s!"heavy beside false: exit {code}, {got}"

def main : IO Unit := do
  IO.FS.withTempDir fun tmp => do
    -- Each is a process of its own: they run side by side.
    let running ← nine.mapM fun c => IO.asTask (prio := .dedicated) do
      expect c.name (← prove tmp s!"examples-realistic/{c.name}" c.name) c.code c.functions c.findings
    let running := (← IO.asTask (prio := .dedicated) (seats tmp)) ::
      (← IO.asTask (prio := .dedicated) (hidden tmp)) :: running
    -- All of them end before the first failure is raised, so no process outlives the folder.
    let results := running.map (·.get)
    for result in results do IO.ofExcept result
  IO.println "realistic programs: OK"
