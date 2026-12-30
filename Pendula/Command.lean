import Pendula.CommandCore
import Pendula.Proof.Replay

set_option autoImplicit false

namespace Pendula.Command

open System Pendula.Proof Pendula.Snapshot

private def configFile : FilePath := "pendula.verify.json"

def selection (text : String) : Except String (FilePath × FilePath × FilePath) := do
  let json ← Lean.Json.parse text
  unless (← json.getObj?).size == 3 do throw "snapshot, certificate, sources"
  let getPath := fun (key : String) => do
    let raw ← json.getObjValAs? String key
    let path := FilePath.mk raw
    unless !raw.trimAscii.isEmpty && path.isRelative && !path.components.contains ".." &&
        !raw.toList.any (fun c => c.toNat < 32 || c == ':') do throw key
    return path
  let pkg ← getPath "snapshot"
  let cert ← getPath "certificate"
  unless pkg.extension == some "pds" && cert.extension == some "pcert" do throw ".pds / .pcert"
  return (pkg, cert, ← getPath "sources")

def verifyArgs : List String → Control Output
  | [pkg, cert, root] => do return .report (← verify pkg cert root)
  | [] => do
    let .ok data ← (readRegular configFile).toBaseIO | block "CONFIG" configFile.toString
    let (pkg, cert, root) ← match selection data with
      | .ok paths => pure paths
      | .error detail => block "CONFIG" detail
    let report ← verify pkg cert root
    unless (← readRegular configFile) == data do block "CONFIG_CHANGED"
    return .report report
  | _ => block "USAGE" "verify [SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR]"

end Pendula.Command
