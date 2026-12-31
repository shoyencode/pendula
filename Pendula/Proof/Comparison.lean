import Pendula.Proof.ComparisonCore
import Pendula.Proof.Replay

set_option autoImplicit false

namespace Pendula.Proof.Comparison

open Pendula.Snapshot

private def leanChecks : IO Checks := do
  let env ← Kernel.environment
  return (Kernel.replay env, Kernel.compareEvidence env)

def analyze (old current : Frozen) (mutation : Bool) : Control Report :=
  analyzeWith leanChecks old current mutation

def compareFiles (baseline proposal : System.FilePath) (mutation : Bool) : Control Report :=
  compareFilesWith leanChecks baseline proposal mutation

end Pendula.Proof.Comparison
