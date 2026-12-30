import Pendula.Proof.Pilot
import Pendula.Proof.ComparisonCore
import Pendula.CommandCore

set_option autoImplicit false

namespace Pendula.PilotCommand

open Pendula.Proof Pendula.Proof.Pilot

/-- The checks of `diff` and `mutations`, with one budget for both. -/
def pilotChecks (unit : Pendula.Front.UnitK) : IO Comparison.Checks := do
  let remaining ← IO.mkRef ({} : Budget)
  return (pilotCheck unit remaining, fun w q e => pilotEvidence unit remaining "comparison" q w e)

/- A certificate only uses numbers up to 4,294,967,295, but parsing a number of
900,000 digits takes minutes, and writing `1e100000` back, 8 characters, takes
seconds. A canonical certificate has no exponent. `Certificate.lean` is shared with
the official checker, so K/2's command refuses such numbers here, before `verify`. -/
def maxNumberLength : Nat := 20

/-- Whether some number of this JSON text, strings left out, is longer than the
limit or has an exponent. -/
def longNumber (text : String) : Bool :=
  let step := fun (inString, escaped, length, found) (c : Char) =>
    if inString then
      (escaped || c != '"', !escaped && c == '\\', 0, found)
    else if c.isDigit || (length > 0 && ['.', 'e', 'E', '+', '-'].contains c) then
      let exponent := length > 0 && (c == 'e' || c == 'E')
      (false, false, length + 1, found || length ≥ maxNumberLength || exponent)
    else (c == '"', false, 0, found)
  (text.foldl step (false, false, 0, false)).2.2.2

/-- Refuses only. A certificate that cannot be read is left to `verify`. -/
private def refuseLongNumbers (cert : System.FilePath) : Control Unit := do
  let long ← (try
    if (← cert.symlinkMetadata).byteSize.toNat > maxCertificateBytes then pure false
    else pure (longNumber (← Pendula.Snapshot.readRegular cert))
    catch _ => pure false : IO Bool)
  if long then rejectCertificate "CERT_NUMBER"

def run (command : String) (args : List String) : IO UInt32 :=
  let display := if ["verify", "diff", "mutations"].contains command then command else "verify"
  Command.run display (["--format", "json", "--verbose"] ++ args)
    (pilot := some pilotLimits) fun paths => do
      match command, paths with
      | "verify", [pkg, cert, sources] =>
        let unit ← loadPilot
        refuseLongNumbers (.mk cert)
        return .report (← verifyWith (preparePilot unit) (.mk pkg) (.mk cert) (.mk sources))
      | "diff", [baseline, proposal] | "mutations", [baseline, proposal] =>
        let unit ← loadPilot
        return .report (← Comparison.compareFilesWith (pilotChecks unit)
          (.mk baseline) (.mk proposal) (command == "mutations"))
      | _, _ =>
        block "USAGE" "verify SNAPSHOT CERTIFICATE SOURCES | diff BASE NEW | mutations BASE MUTANT_DIR"

end Pendula.PilotCommand
