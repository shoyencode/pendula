import Pendula.Proof.ReplayCore
import Pendula.Proof.Kernel

set_option autoImplicit false

namespace Pendula.Proof

open System Pendula.Front Pendula.Snapshot

def confirm (env : Lean.Environment) : UnitK → Obligation → Record → Control FunctionReport :=
  confirmWith (Kernel.replay env)

def replay (f : Frozen) (cert : Certificate) : Control Report :=
  replayWith (Kernel.replay <$> Kernel.environment) f cert

def verify (pkg cert root : FilePath) : Control Report :=
  verifyWith (Kernel.replay <$> Kernel.environment) pkg cert root

end Pendula.Proof
