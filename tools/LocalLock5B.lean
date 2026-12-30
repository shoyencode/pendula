import Pendula.Snapshot

set_option autoImplicit false

namespace Pendula.LocalLock5B

open System Pendula.Snapshot Lean

private def checkDirectory (path : FilePath) : IO Unit := do
  unless path.isAbsolute && !(path.toString.splitOn "/").contains ".." do
    throw <| IO.userError s!"PATH: chemin absolu sans .. requis : {path}"
  let mut dir : FilePath := "/"
  for part in path.components do
    dir := dir / part
    unless (← dir.symlinkMetadata).type == .dir do
      throw <| IO.userError s!"DIRECTORY: {dir}"

private def checkDestination (source destination : FilePath) : IO Unit := do
  unless destination.isAbsolute && !(destination.toString.splitOn "/").contains ".." do
    throw <| IO.userError s!"PATH: destination absolue sans .. requise : {destination}"
  let some parent := destination.parent | throw <| IO.userError "DESTINATION_PARENT"
  checkDirectory parent
  let sourceReal ← IO.FS.realPath source
  let parentReal ← IO.FS.realPath parent
  let src := sourceReal.toString
  let dst := parentReal.toString
  if dst == src || dst.startsWith (src ++ "/") then
    throw <| IO.userError "OUTPUT_IN_SOURCES"

private def createPrivate (destination : FilePath) : IO Unit := do
  if let .ok _ ← destination.symlinkMetadata.toBaseIO then
    throw <| IO.userError s!"DESTINATION_NOT_NEW: {destination}"
  let result ← IO.Process.output {
    cmd := "/usr/bin/mkdir", args := #["-m", "700", "--", destination.toString] }
  unless result.exitCode == 0 && result.stderr.isEmpty do
    throw <| IO.userError s!"DESTINATION_CREATE: {result.stderr}"

private def report (action : String) (f : Frozen) : IO String := do
  let keys ← f.moduleKeys
  let subject ← sha256 f.unit.render
  return (Json.mkObj [
    ("format", toJson ("pendula-local-lock-result/1" : String)),
    ("action", toJson action),
    ("snapshot", toJson f.id),
    ("subject", toJson subject),
    ("modules", toJson (keys.map fun (name, key) =>
      Json.mkObj [("name", toJson name), ("key", toJson key)])),
    ("host", toJson System.Platform.target),
    ("proof", toJson ("none" : String)),
    ("publication", toJson ("NO" : String))]).compress

private def freeze (source destination : FilePath) : IO String := do
  checkDirectory source
  checkDestination source destination
  let f ← IO.ofExcept (← prepare source)
  createPrivate destination
  let (path, captured) ← IO.ofExcept (← captureFrozen source destination)
  unless captured.id == f.id do throw <| IO.userError "SOURCES_CHANGED"
  let reopened ← reopen path
  requireUnchanged reopened path source
  report "freeze" reopened

private def rebuild (source lock destination : FilePath) : IO String := do
  checkDirectory source
  unless lock.isAbsolute && !(lock.toString.splitOn "/").contains ".." do
    throw <| IO.userError "PATH: verrou absolu sans .. requis"
  let some lockParent := lock.parent | throw <| IO.userError "LOCK_PARENT"
  checkDirectory lockParent
  checkDestination source destination
  let expected ← reopen lock
  requireUnchanged expected lock source
  let expectedKeys ← expected.moduleKeys
  createPrivate destination
  for input in expected.package.inputs do
    IO.FS.writeBinFile (destination / input.path) input.text.toUTF8
  let rebuilt ← IO.ofExcept (← prepare destination)
  unless rebuilt.id == expected.id && rebuilt.unit.render == expected.unit.render &&
      (← rebuilt.moduleKeys) == expectedKeys do
    throw <| IO.userError "REBUILD_MISMATCH"
  requireUnchanged expected lock source
  requireCurrent rebuilt destination
  report "rebuild" rebuilt

def main (args : List String) : IO UInt32 := do
  try
    unless (System.Platform.target.splitOn "-").contains "linux" do
      throw <| IO.userError "LINUX_ONLY"
    let output ← match args with
      | ["freeze", source, destination] => freeze source destination
      | ["rebuild", source, lock, destination] => rebuild source lock destination
      | _ => throw <| IO.userError "USAGE: freeze SOURCE DEST | rebuild SOURCE LOCK DEST"
    IO.println output
    return 0
  catch e =>
    let branch := match args with
      | "freeze" :: _ => "freeze"
      | "rebuild" :: _ => "rebuild"
      | _ => "usage"
    IO.eprintln s!"5B host={System.Platform.target} clause=local-lock branch={branch}: {e}"
    return 2

end Pendula.LocalLock5B

def main (args : List String) : IO UInt32 :=
  Pendula.LocalLock5B.main args
