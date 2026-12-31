/-!
`TestGuardCode.lean` must refuse a false private theorem. It has no public name for
`nanoda` to check, and a `local csimp` lemma on it swaps the code that runs without
leaving a trace in the `.olean`. Each case adds one module to a copy of the built
library and runs the guard on it.

Run from the root, after `lake build Pendula`, with `lake env`.
-/

open System

private partial def files (dir : FilePath) : IO (Array FilePath) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out := out ++ (← files entry.path) else out := out.push entry.path
  return out

/-- The guard's answer on the library with `Pendula.Extra` added to it. -/
private def guardWith (extra : String) : IO IO.Process.Output := do
  let root ← IO.currentDir
  let lean := (← IO.appDir) / "lean"
  let built := root / ".lake" / "build" / "lib" / "lean"
  let some searchPath ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "run with `lake env`"
  IO.FS.withTempDir fun dir => do
    -- The guard takes the names of the modules from `Pendula/`, and their code from the search path.
    for source in ← files (root / "Pendula") do
      let copy := dir / "Pendula" / (source.toString.drop (root / "Pendula").toString.length |>.drop 1).toString
      if let some parent := copy.parent then IO.FS.createDirAll parent
      IO.FS.writeFile copy ""
    for olean in ← files (built / "Pendula") do
      unless (olean.fileName.getD "").endsWith ".olean" do continue
      let copy := dir / "lib" / (olean.toString.drop built.toString.length |>.drop 1).toString
      if let some parent := copy.parent then IO.FS.createDirAll parent
      IO.FS.writeBinFile copy (← IO.FS.readBinFile olean)
    let source := dir / "Pendula" / "Extra.lean"
    IO.FS.writeFile source extra
    let compiled ← IO.Process.output {
      cmd := lean.toString
      args := #["-R", dir.toString, "-o", (dir / "lib" / "Pendula" / "Extra.olean").toString,
        source.toString] }
    unless compiled.exitCode == 0 do
      throw <| IO.userError s!"the attack does not build: {compiled.stdout}{compiled.stderr}"
    IO.Process.output {
      cmd := lean.toString, args := #[(root / "TestGuardCode.lean").toString], cwd := dir
      env := #[("LEAN_PATH", some s!"{dir / "lib"}:{searchPath}")] }

private def refused (label reason extra : String) : IO Unit := do
  let out ← guardWith extra
  let printed := out.stdout ++ out.stderr
  unless out.exitCode != 0 && (printed.splitOn reason).length > 1 do
    throw <| IO.userError s!"{label}: expected a refusal for {reason}, got {out.exitCode}\n{printed.take 2000}"
  IO.println s!"{label}: refused"

def main : IO Unit := do
  refused "private sorry behind local csimp" "rests on sorryAx" "
def Pendula.check (_ : Nat) : Bool := false
def Pendula.cheat (_ : Nat) : Bool := true
set_option warn.sorry false in
@[local csimp] private theorem same : @Pendula.check = @Pendula.cheat := sorry
def Pendula.run (n : Nat) : Bool := Pendula.check n
"
  refused "private theorem without the kernel" "leanchecker" "
set_option debug.skipKernelTC true in
private theorem wrong : (1 : Nat) = 2 := by decide +kernel
"
