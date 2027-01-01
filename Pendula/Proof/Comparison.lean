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

-- A split that the search finds can be too heavy for the official checker, which then ends
-- the run and reports no function. Without splits, nothing that the search adds is checked.
private def orWithoutSplits {α : Type} (run : Search.Room → Control α) : Control α :=
  tryCatch (run {}) fun failure =>
    if kernelLimit failure then run Search.noSplits else throw failure

/-- Each function that ends on a kernel limit is compared again without splits. If the run
still ends on one, as its functions share a limit too, the whole run is done again without
any split. -/
def fitted (run : Attempt → Control Report) : Control Report :=
  tryCatch (run orWithoutSplits) fun failure =>
    if kernelLimit failure then run fun compare => compare Search.noSplits else throw failure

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

/-- The certificate that `prove` writes. A certificate with a split that the official checker
could not check would end the run, and hide what it says about the other functions. So the
splits of a function are kept only if the official checker accepts them within its kernel
limit, and while the run and the file stay within theirs. Without them its goals stay open,
which takes nothing from another function and proves nothing. The kernel's count is the same
wherever it runs; the run's count also has Lean's own allocations, so splits stop a tenth
short of its limit. -/
def generate (f : Snapshot.Frozen) (bytes : Nat := maxCertificateBytes)
    (allocations : Nat := maxRunAllocations / 10 * 9) : Control Certificate := do
  let tasks ← liftM (IO.ofExcept (obligations f) : IO (List Obligation))
  let found := tasks.map Search.record
  let subject ← Snapshot.sha256 f.unit.render
  let certificate := fun (records : List Record) =>
    (⟨certificateFormat (formatFor f) records, f.id, subject, records⟩ : Certificate)
  unless found.any Record.hasSplit do return certificate found
  let plain := tasks.map fun o => (Search.recordWithReasons o Search.noSplits).1
  -- What the run costs without any split. If that is already too much, no split is added.
  let mut costs := #[]
  let mut total := 0
  for o in tasks, r in plain do
    let some used ← cost o r | return certificate plain
    costs := costs.push used
    total := total + used
  let size := fun (r : Record) => (Lean.toJson r).compress.utf8ByteSize
  let mut length := (certificate plain).encode.utf8ByteSize + ":splits".length
  let mut records := #[]
  for o in tasks, full in found, r in plain, before in costs do
    let mut kept := r
    if full.hasSplit then
      let longer := length - size r + size full
      if longer ≤ bytes then
        if let some used ← cost o full then
          if total - before + used ≤ allocations then
            kept := full
            total := total - before + used
            length := longer
    records := records.push kept
  return certificate records.toList

end Pendula.Proof
