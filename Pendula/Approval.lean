import Pendula.Snapshot
import Std.Time

set_option autoImplicit false

namespace Pendula.Approval

open System Pendula.Snapshot Pendula.Front

structure Policy where
  project : String
  generation : Nat
  expires : Nat
  deriving Lean.FromJson

-- Neither the candidate nor a command line option chooses the trust anchor.
def authority : FilePath :=
  if System.Platform.isWindows then "C:\\Program Files\\Pendula\\K2" else "/etc/pendula/k2"

private def sshKeygen : String :=
  if System.Platform.isWindows then "C:\\Windows\\System32\\OpenSSH\\ssh-keygen.exe"
  else "/usr/bin/ssh-keygen"

private def requireSupported (f : Frozen) (operation : String) : IO Unit := do
  unless f.unit.tables.isEmpty do
    throw <| IO.userError s!"{tableUnsupported}: {operation}"

def reference (f : Frozen) (project : String) (generation : Nat) : IO String := do
  requireSupported f "reference"
  unless !project.isEmpty && project.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') &&
      generation > 0 do throw <| IO.userError "REFERENCE_ID: projet ou génération invalide"
  let mut lines := #["pendula-reference/1", s!"project={project} generation={generation}", f.package.profile]
  let imported := f.sources.flatMap fun s => s.imports.map (·.text)
  for src in f.sources do
    let deps := String.intercalate "," (src.imports.map (·.text))
    lines := lines.push s!"module {src.name.text} file={src.name.file} imports=[{deps}]"
  for record in f.unit.records do lines := lines.push record.render
  for d in f.unit.program do
    let isLibrary := imported.any fun name => d.name.text.startsWith (name ++ "::")
    lines := lines.push (d.render (d.constant || isLibrary))
  return String.intercalate "\n" (lines.toList ++ f.unit.renderConstants) ++ "\n"

private structure AuthorityFiles where
  policy : String
  signers : String
  approved : String
  signature : String
  deriving BEq

private def readAuthority (root : FilePath) : IO AuthorityFiles := do
  try
    unless (← root.symlinkMetadata).type == .dir do
      throw <| IO.userError "répertoire ordinaire requis"
    return ⟨← readRegular (root / "policy.json"), ← readRegular (root / "allowed_signers"),
      ← readRegular (root / "reference.pdr"), ← readRegular (root / "reference.pdr.sig")⟩
  catch e =>
    throw <| IO.userError s!"AUTHORITY_UNAVAILABLE: {e}"

private def requireValid (policy : Policy) : IO Unit := do
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  if now < 0 || now ≥ Int.ofNat policy.expires then
    throw <| IO.userError "AUTHORITY_EXPIRED"

private def verify (files : AuthorityFiles) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let signers := dir / "allowed_signers"
    let sig := dir / "reference.pdr.sig"
    IO.FS.writeBinFile signers files.signers.toUTF8
    IO.FS.writeBinFile sig files.signature.toUTF8
    let result ← IO.Process.binOutput {
      cmd := sshKeygen
      args := #["-Y", "verify", "-f", signers.toString, "-I", "pendula-reviewer",
        "-n", "pendula-k2-reference-v1", "-s", sig.toString]
    } (some files.approved.toUTF8)
    unless result.exitCode == 0 do
      throw <| IO.userError s!"SIGNATURE_REJECTED: OpenSSH ({result.exitCode})"

private def checkFrozen (f : Frozen) (trusted snapshot root : FilePath) : IO String := do
  let files ← readAuthority trusted
  let policy : Policy ← IO.ofExcept (Lean.Json.parse files.policy >>= Lean.fromJson?)
  requireValid policy
  verify files
  requireCurrent f root
  let proposed ← reference f policy.project policy.generation
  unless proposed == files.approved do
    throw <| IO.userError "REFERENCE_MISMATCH: révision humaine requise"
  let refId ← sha256 proposed
  let report ← f.report
  unless (← readAuthority trusted) == files do throw <| IO.userError "AUTHORITY_CHANGED"
  requireUnchanged f snapshot root
  requireValid policy
  return s!"REFERENCE_MATCH project={policy.project} generation={policy.generation} reference={refId} {report}"

def checkSnapshot (trusted snapshot root : FilePath) : IO (Except UnitK String) := do
  let f ← reopen snapshot
  if !f.unit.tables.isEmpty then return .error f.unit
  return .ok (← checkFrozen f trusted snapshot root)

-- The CLI supplies the fixed installation directory. Tests use isolated fixtures.
def checkAt (trusted snapshot root : FilePath) : IO String := do
  match ← checkSnapshot trusted snapshot root with
  | .ok report => return report
  | .error _ => throw <| IO.userError s!"{tableUnsupported}: check"

end Pendula.Approval
