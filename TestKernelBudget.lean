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

def main : IO Unit := do
  expectProved 200
  -- 600 such functions exceed the run's limit: the whole run ends without a report.
  let .error failure ← verifyMany 600 | throw <| IO.userError "600 functions: no run limit"
  unless failure.issue.tag == "KERNEL_STEPS" do
    throw <| IO.userError s!"600 functions: {failure.issue.tag}"
  -- The next run starts from zero.
  expectProved 1
  IO.println "kernel budget: OK"
