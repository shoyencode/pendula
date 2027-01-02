import Pendula.Proof.ComparisonCore
import Pendula.Proof.Replay

set_option autoImplicit false

namespace Pendula.Proof.Comparison

open Pendula.Snapshot

private def leanChecks : IO Checks := do
  let env ← Kernel.environment
  return (Kernel.replay env, Kernel.compareEvidence env)

/-- Whether the official checker stopped on one of its kernel limits. -/
def kernelLimit (failure : Failure) : Bool :=
  ["KERNEL_STEPS", "KERNEL_DEPTH", "KERNEL_MEMORY"].contains failure.issue.tag

-- The first of these that does not end on a kernel limit, or the last one.
private def firstFitting {α : Type} (last : Control α) : List (Control α) → Control α
  | [] => last
  | first :: rest => tryCatch first fun failure =>
    if kernelLimit failure then firstFitting last rest else throw failure

-- What the search finds over the limits of `closed` can be too heavy for the official
-- checker, which then ends the run and reports no function. So the splits are given up
-- first, and then, if a counterexample is too heavy as well, all that is over the limits.
private def orLighter (run : Search.Room → Control FunctionReport) : Control FunctionReport :=
  firstFitting (run Search.noSearch) [run {}, run Search.noSplits]

/-- Each function that ends on a kernel limit is compared again with less. If the run still
ends on one, as its functions share a limit too, the whole run is done again: without any
split, then as if no goal over the limits had been searched. -/
def fitted (run : Attempt → Control Report) : Control Report :=
  firstFitting (run fun compare => compare Search.noSearch)
    [run orLighter, run fun compare => compare Search.noSplits]

def analyze (old current : Frozen) (mutation : Bool) : Control Report :=
  fitted fun attempt => analyzeWith leanChecks old current mutation attempt

def compareFiles (baseline proposal : System.FilePath) (mutation : Bool) : Control Report :=
  fitted fun attempt => compareFilesWith leanChecks baseline proposal mutation attempt

end Pendula.Proof.Comparison

namespace Pendula.Proof

-- What one check of a record costs the run, or `none` if it ends on a kernel limit.
private def cost (o : Obligation) (r : Record) : Control (Option Nat) := do
  let env ← Kernel.environment -- The count starts again.
  tryCatch (do
      discard <| Kernel.replay env o r
      return some (← Kernel.runUsed))
    fun failure => if Comparison.kernelLimit failure then pure none else throw failure

/-- A split that is checked and then left out costs that check, and does not count in the run.
`prove` adds up this work: the allocations of a check whose split does not fit in the run, and a
sixteenth of a run for a check that ends on the kernel limit, which can take 20 s. Past this
total it tries no other split (issue 143). -/
def maxDiscardedWork := maxRunAllocations / 2

/-- The certificate that `prove` writes. What the search finds for a goal over the limits of
`closed`, a split or a counterexample, could end the official checker's run, and hide what it
says about the other functions. So each function first gets the record without it. It gets
its counterexamples, then its splits, only if the official checker accepts them within its
kernel limit, and while the run and the file stay within theirs. A split that is left out
proves nothing; only past `maxDiscardedWork` is another function's split not tried, and never a
counterexample. A function that it keeps from a proof is returned beside the certificate: one
that the split left out could have proved. The kernel's count is the same
wherever it runs; the run's count also has Lean's own allocations, so this stops a tenth
short of its limit. -/
def generateNoting (f : Snapshot.Frozen) (bytes : Nat := maxCertificateBytes)
    (allocations : Nat := maxRunAllocations / 10 * 9) (discards : Nat := maxDiscardedWork) :
    Control (Certificate × List String) := do
  let tasks ← liftM (IO.ofExcept (obligations f) : IO (List Obligation))
  let subject ← Snapshot.sha256 f.unit.render
  let certificate := fun (records : List Record) =>
    (⟨certificateFormat (formatFor f) records, f.id, subject, records⟩ : Certificate)
  let text := fun (r : Record) => (Lean.toJson r).compress
  let record := fun (room : Search.Room) (o : Obligation) => (Search.recordWithReasons o room).1
  let found := tasks.map Search.record
  let bare := tasks.map (record Search.noSearch)
  if found.map text == bare.map text then return (certificate found, [])
  -- What the run costs with the bare records. If that is already too much, nothing is added.
  let mut costs := #[]
  let mut total := 0
  for o in tasks, r in bare do
    let some used ← cost o r | return (certificate bare, [])
    costs := costs.push used
    total := total + used
  let mut records := bare.toArray
  let mut length := (certificate bare).encode.utf8ByteSize + ":splits".length
  let mut discarded := 0
  let mut untried := #[]
  for better in [tasks.map (record Search.noSplits), found] do
    let mut i := 0
    for o in tasks, r in better do
      let kept := records[i]?.map text
      if kept != some (text r) && r.hasSplit && discarded ≥ discards then
        let proves := fun (e : Evidence) => e.isClosed || e.isSplit
        if r.domain matches .witness _ then
          if [r.violation, r.undefinedPost, r.ambiguous].all proves then
            untried := untried.push r.name
      else if kept != some (text r) then
        let longer := length - (kept.getD "").utf8ByteSize + (text r).utf8ByteSize
        if longer ≤ bytes then
          let mut taken := false
          let price ← cost o r
          if let some used := price then
            let before := costs[i]?.getD 0
            if total - before + used ≤ allocations then
              records := records.set! i r
              costs := costs.set! i used
              total := total - before + used
              length := longer
              taken := true
          if r.hasSplit && !taken then
            discarded := discarded + price.getD (maxRunAllocations / 16)
      i := i + 1
  return (certificate records.toList, untried.toList)

/-- The certificate alone. -/
def generate (f : Snapshot.Frozen) (bytes : Nat := maxCertificateBytes)
    (allocations : Nat := maxRunAllocations / 10 * 9) (discards : Nat := maxDiscardedWork) :
    Control Certificate :=
  Prod.fst <$> generateNoting f bytes allocations discards

/-- In the report of `prove`, a goal left open over the limits, in a function that the bound keeps
from a proof, names that bound and not the limit of the formula: the function may be proved in a
smaller source folder. The certificate does not say it, so `verify` cannot. -/
def nameUntried (untried : List String) (report : Report) : Report :=
  {report with functions := report.functions.map fun f =>
    if !untried.contains f.decl.name.text then f else
    {f with diagnostics := f.diagnostics.map fun d =>
      if d.reason == some "BRANCH_LIMIT" then {d with reason := some "SPLIT_BUDGET"} else d}}

end Pendula.Proof
