import Pendula.Eval
import Lean.Data.Json

set_option autoImplicit false

namespace Pendula.Snapshot

open System Pendula.Front

structure Input where
  path : String
  text : String
  deriving BEq, Lean.ToJson, Lean.FromJson

structure Package where
  profile : String
  inputs : List Input
  deriving Lean.ToJson, Lean.FromJson

structure Frozen where
  id : String
  package : Package
  sources : List Source
  unit : UnitK

def profile : String :=
  s!"pendula-snapshot/1 front=1D.1 lean={Lean.versionString}@{Lean.githash} target=K/2 scope=library policy=pure-i32-v1 axioms=none proof=none"

def recordProfile : String :=
  s!"pendula-snapshot/1 front=2A.1 lean={Lean.versionString}@{Lean.githash} target=K/2 scope=library policy=pure-records-v1 axioms=none proof=none"

def tableProfile : String :=
  s!"pendula-snapshot/1 front=2E.1 lean={Lean.versionString}@{Lean.githash} target=K/2 scope=library policy=pure-tables-v1 axioms=none proof=none"

def profileFor (unit : UnitK) : String :=
  if !unit.tables.isEmpty then tableProfile
  else if !unit.records.isEmpty then recordProfile
  else profile

private def encode (p : Package) : String := (Lean.toJson p).compress

private def powershell := "C:\\Windows\\System32\\WindowsPowerShell\\v1.0\\powershell.exe"

def sha256 (data : String) : IO String := do
  -- Only a fixed command is interpreted. Source bytes travel on stdin.
  let process : IO.Process.SpawnArgs :=
    if System.Platform.isWindows then
      { cmd := powershell
        args := #["-NoProfile", "-NonInteractive", "-Command",
          "[BitConverter]::ToString([Security.Cryptography.SHA256]::Create().ComputeHash([Console]::OpenStandardInput())).Replace('-','').ToLowerInvariant()"] }
    else { cmd := "/usr/bin/sha256sum" }
  let out ← IO.Process.output process (some data)
  let digest := (out.stdout.trimAscii.toString.splitOn " ").headD ""
  unless out.exitCode == 0 && out.stderr.isEmpty && digest.length == 64 &&
      digest.toList.all Char.isHexDigit do
    throw <| IO.userError s!"DIGEST_UNAVAILABLE: {out.stderr}"
  return digest.toLower

def readRegular (path : FilePath) : IO String := do
  let info ← path.symlinkMetadata
  unless info.type == .file && info.numLinks == 1 do
    throw <| IO.userError s!"NOT_REGULAR: {path}"
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes
    | throw <| IO.userError s!"UTF8: {path}"
  return text

private def validateNames (paths : List String) : IO Unit := do
  let mut seen := #[]
  for path in paths do
    let [stem, "pdl"] := path.splitOn "." | throw <| IO.userError "SOURCE_NAME: fichier .pdl attendu"
    let key := stem.toLower
    let device := ["con", "prn", "aux", "nul"].contains key ||
      ((key.startsWith "com" || key.startsWith "lpt") && key.length == 4 &&
        "123456789".toList.contains key.back)
    unless !stem.isEmpty && stem.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') &&
        !device && !seen.contains key do
      throw <| IO.userError "SOURCE_NAME: nom non portable ou collision de casse"
    seen := seen.push key

private def checkRoot (root : FilePath) : IO Unit := do
  if Platform.isWindows then
    -- Lean 4.37.1 reports a junction as a directory. Check the Windows
    -- attributes of the path and its immediate entries in one process.
    let script := String.intercalate "\n" [
      "$ErrorActionPreference='Stop'",
      "$root=[IO.DirectoryInfo]::new($env:PENDULA_SOURCE_ROOT)",
      "for ($p=$root; $null -ne $p; $p=$p.Parent) {",
      "  if (!$p.Exists -or ($p.Attributes -band [IO.FileAttributes]::ReparsePoint)) {exit 3}",
      "}",
      "foreach ($f in $root.EnumerateFileSystemInfos()) {",
      "  if ($f.Attributes -band [IO.FileAttributes]::ReparsePoint) {exit 4}",
      "}",
      "[Console]::Write('OK')"]
    let result ← IO.Process.output {
      cmd := powershell, args := #["-NoProfile", "-NonInteractive", "-Command", script]
      env := #[("PENDULA_SOURCE_ROOT", some root.toString)] }
    if result.exitCode == 3 then throw <| IO.userError s!"SOURCE_ROOT: {root}"
    if result.exitCode == 4 then throw <| IO.userError s!"NOT_REGULAR: {root}"
    unless result.exitCode == 0 && result.stderr.isEmpty && result.stdout == "OK" do
      throw <| IO.userError s!"INDETERMINATE: FILE_ATTRIBUTES {result.stderr}"
  else
    let mut dir : FilePath := if root.isAbsolute then "/" else "."
    for part in root.components do
      dir := dir / part
      unless (← dir.symlinkMetadata).type == .dir do
        throw <| IO.userError s!"SOURCE_ROOT: {dir}"

private def inventory (root : FilePath) : IO (List Input) := do
  checkRoot root
  let names : List String := (← root.readDir).toList.map (·.fileName) |>.mergeSort
  validateNames names
  names.mapM fun (path : String) => do return ⟨path, ← readRegular (root / path)⟩

private def reconstruct (inputs : List Input) (claimed : Option String := none) :
    IO (Except Issue Frozen) := do
  let names := inputs.map (·.path)
  validateNames names
  unless names == names.mergeSort do throw <| IO.userError "SNAPSHOT_ORDER"
  let sources ← match inputs.mapM (fun f => parseSource f.path f.text) with
    | .ok sources => pure sources
    | .error issue => return .error issue
  unless sources.any (!·.tables.isEmpty) do
    let historical := if sources.any (!·.records.isEmpty) then recordProfile else profile
    if claimed.any (· != historical) then throw <| IO.userError "PROFILE_CHANGED"
  let unit ← match build sources with
    | .ok unit => pure unit
    | .error issue => return .error issue
  let expected := profileFor unit
  if claimed.any (· != expected) then throw <| IO.userError "PROFILE_CHANGED"
  let p : Package := ⟨expected, inputs⟩
  let id ← sha256 (encode p)
  return .ok ⟨id, p, sources, unit⟩

-- Publish only complete bytes without overwriting an existing file. DrvFS
-- does not implement rename-if-new, but supports hard links on NTFS.
def publishNew (path : FilePath) (text : String) : IO Unit := do
  let stage := (path.parent.getD ".") / s!".pendula-{← IO.monoNanosNow}"
  IO.FS.createDir stage
  let tmp := stage / "pending"
  try
    IO.FS.writeBinFile tmp text.toUTF8
    IO.FS.hardLink tmp path
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp
    IO.FS.removeDir stage

private def changed (old : Frozen) (current : List Input) : String := Id.run do
  let mut affected : List (String × String) := []
  let mut changes := #[]
  for f in old.package.inputs, src in old.sources do
    let next := current.find? (·.path == f.path)
    if next != some f then
      let what := if next.isNone then "removed" else "modified"
      changes := changes.push s!"{what} {f.path}"
      affected := (src.name.text, src.name.text) :: affected
  for f in current do
    unless old.package.inputs.any (·.path == f.path) do
      changes := changes.push s!"added {f.path}"
  -- Follow the old graph even if the edited sources no longer parse.
  for _ in old.sources do
    let count := affected.length
    for src in old.sources do
      if affected.any (·.1 == src.name.text) then continue
      for dep in src.imports do
        if let some chain := affected.lookup dep.text then
          affected := (src.name.text, s!"{chain} -> {src.name.text}") :: affected
          break
    if count == affected.length then break
  let invalid := affected.reverse.map fun (_, chain) => "invalidated " ++ chain
  return String.intercalate "\n" (changes.toList ++ invalid)

def requireCurrent (f : Frozen) (root : FilePath) : IO Unit := do
  let current ← inventory root
  unless f.package.inputs == current do
    throw <| IO.userError s!"STALE {f.id}\n{changed f current}"

def prepare (root : FilePath) : IO (Except Issue Frozen) := do
  let result ← reconstruct (← inventory root)
  if let .ok f := result then requireCurrent f root
  return result

def captureFrozen (root outDir : FilePath) : IO (Except Issue (FilePath × Frozen)) := do
  if (← IO.FS.realPath root) == (← IO.FS.realPath outDir) then
    throw <| IO.userError "OUTPUT_IN_SOURCES"
  let f ← match ← reconstruct (← inventory root) with
    | .ok f => pure f
    | .error e => return .error e
  let path := outDir / (f.id ++ ".pds")
  let bytes := encode f.package
  requireCurrent f root
  if ← path.pathExists then
    unless (← readRegular path) == bytes do throw <| IO.userError "SNAPSHOT_CONFLICT"
  else
    publishNew path bytes
  return .ok (path, f)

def captureChecked (root outDir : FilePath) : IO (Except Issue FilePath) := do
  return (← captureFrozen root outDir).map Prod.fst

def capture (root outDir : FilePath) : IO FilePath := do
  IO.ofExcept (← captureChecked root outDir)

def reopen (path : FilePath) : IO Frozen := do
  let data ← readRegular path
  let p : Package ← IO.ofExcept (Lean.Json.parse data >>= Lean.fromJson?)
  unless encode p == data do throw <| IO.userError "SNAPSHOT_NONCANONICAL"
  let f ← IO.ofExcept (← reconstruct p.inputs (some p.profile))
  unless path.fileName == some (f.id ++ ".pds") do throw <| IO.userError "SNAPSHOT_ID"
  return f

def requirePackage (f : Frozen) (path : FilePath) : IO Unit := do
  unless (← readRegular path) == encode f.package do
    throw <| IO.userError s!"SNAPSHOT_CHANGED: {f.id}"

def requireUnchanged (f : Frozen) (path root : FilePath) : IO Unit := do
  requirePackage f path
  requireCurrent f root

def Frozen.report (f : Frozen) : IO String := do
  let subject ← sha256 f.unit.render
  return s!"snapshot={f.id} subject={subject} host={System.Platform.target} proof=none publication=NO"

-- A future cache may offer candidates under these keys, never verdicts.
def Frozen.moduleKeys (f : Frozen) : IO (List (String × String)) := do
  let mut keys : List (String × String) := []
  for s in ← IO.ofExcept (orderSources f.sources) do
    let some input := f.package.inputs.find? (·.path == s.name.file)
      | throw <| IO.userError "INTERNAL: source absente"
    let deps ← s.imports.mapM fun dep => do
      let some key := keys.lookup dep.text | throw <| IO.userError "INTERNAL: import absent"
      pure (dep.text, key)
    let key ← sha256 (Lean.toJson (f.package.profile, input, deps)).compress
    keys := (s.name.text, key) :: keys
  return keys.reverse

end Pendula.Snapshot
