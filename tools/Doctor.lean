import Pendula.Command

set_option autoImplicit false

open System Pendula.Proof Pendula.Snapshot

private def inspectHost (args : List String) : Control Pendula.Command.Output := do
  unless args.isEmpty do block "USAGE" "doctor"
  let root ← IO.currentDir
  let lean ← Lean.getBuildDir
  for notice in ["LICENSE", "LICENSES"] do
    unless ← (lean / notice).pathExists do block "TOOLCHAIN_UNAVAILABLE" notice
  let reader := !(← (root / "Main.lean").pathExists)
  let ssh : FilePath := if Platform.isWindows then "C:\\Windows\\System32\\OpenSSH\\ssh-keygen.exe"
    else "/usr/bin/ssh-keygen"
  let hasSSH ← ssh.pathExists
  if !reader && !hasSSH then block "INDETERMINATE" s!"OPENSSH_MISSING: {ssh}"
  unless (← sha256 "abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" do
    block "INDETERMINATE" "SHA256_MISMATCH"
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "probe"
    publishNew path "Pendula"
    unless (← readRegular path) == "Pendula" do block "INDETERMINATE" "TEMP_IO"
  discard Kernel.environment
  let role := if reader then "reader" else "full"
  return .plain (String.intercalate "\n" [
    s!"Pendula 2A host={Platform.target} role={role} root={root}",
    s!"lean={Lean.versionString}@{Lean.githash} home={lean} ssh-keygen={hasSSH}",
    s!"profile={formatVersion} records={recordFormatVersion} model=loaded proof=none publication=NO"])

def main (args : List String) : IO UInt32 :=
  Pendula.Command.run "doctor" args inspectHost
