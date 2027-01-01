import Pendula.Proof.Pilot
import Pendula.Proof.ComparisonCore
import Pendula.CommandCore

set_option autoImplicit false

namespace Pendula.PilotCommand

open Pendula.Proof Pendula.Proof.Pilot

/-- The checks of `diff` and `mutations`, each with its own budget, out of one for the run. -/
def pilotChecks (unit : Pendula.Front.UnitK) : IO Comparison.Checks := do
  -- A comparison follows the checks of its function, whose name `last` keeps.
  let (run, met, last) ← (do
    return (← IO.mkRef pilotRunBudget, ← IO.mkRef [], ← IO.mkRef "") :
    IO (IO.Ref Budget × IO.Ref (List (String × String)) × IO.Ref String))
  return (fun o r => do
      last.set o.decl.name.text
      naming met o.decl.name.text <| budgeted run fun remaining => pilotCheck unit remaining o r,
    fun w q e => do
      naming met (← last.get) <|
        budgeted run fun remaining => pilotEvidence unit remaining "comparison" q w e)

def run (command : String) (args : List String) : IO UInt32 :=
  let display := if ["verify", "diff", "mutations"].contains command then command else "verify"
  Command.run display (["--format", "json", "--verbose"] ++ args)
    (pilot := some pilotLimits) fun paths => do
      match command, paths with
      | "verify", [pkg, cert, sources] =>
        let unit ← loadPilot
        return .report (← verifyWith (preparePilot unit) (.mk pkg) (.mk cert) (.mk sources))
      | "diff", [baseline, proposal] | "mutations", [baseline, proposal] =>
        let unit ← loadPilot
        return .report (← Comparison.compareFilesWith (pilotChecks unit)
          (.mk baseline) (.mk proposal) (command == "mutations"))
      | _, _ =>
        block "USAGE" "verify SNAPSHOT CERTIFICATE SOURCES | diff BASE NEW | mutations BASE MUTANT_DIR"

end Pendula.PilotCommand
