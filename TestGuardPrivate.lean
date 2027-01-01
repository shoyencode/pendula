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

/-- The guard's answer on the library with `extra` as the module of `Pendula/` named by
`file`, which is added to it or takes the place of the one there, `inVerify` added at the
end of `Verify.lean` and `inMain` at the end of `Main.lean`. -/
private def guardWith (extra inVerify inMain file : String) : IO IO.Process.Output := do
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
    -- K/2's program is compiled from this example, beside the module that reads it.
    IO.FS.createDirAll (dir / "examples-noyau")
    for input in ← files (root / "examples-noyau") do
      IO.FS.writeBinFile (dir / "examples-noyau" / input.fileName.get!) (← IO.FS.readBinFile input)
    IO.FS.writeFile (dir / "Main.lean") ((← IO.FS.readFile (root / "Main.lean")) ++ inMain)
    IO.FS.writeFile (dir / "Verify.lean") ((← IO.FS.readFile (root / "Verify.lean")) ++ inVerify)
    let source := dir / "Pendula" / s!"{file}.lean"
    IO.FS.writeFile source extra
    let compiled ← IO.Process.output {
      cmd := lean.toString
      args := #["-R", dir.toString, "-o", (dir / "lib" / "Pendula" / s!"{file}.olean").toString,
        source.toString] }
    unless compiled.exitCode == 0 do
      throw <| IO.userError s!"the attack does not build: {compiled.stdout}{compiled.stderr}"
    IO.Process.output {
      cmd := lean.toString, args := #[(root / "TestGuardCode.lean").toString], cwd := dir
      env := #[("LEAN_PATH", some s!"{dir / "lib"}:{searchPath}")] }

private def check (label reason extra inVerify file inMain : String) : IO Unit := do
  let out ← guardWith extra inVerify inMain file
  let printed := out.stdout ++ out.stderr
  unless out.exitCode != 0 && (printed.splitOn reason).length > 1 do
    throw <| IO.userError s!"{label}: expected a refusal for {reason}, got {out.exitCode}\n{printed.take 2000}"
  IO.println s!"{label}: refused"

/-- The cases that `main` lists, to run together. -/
private abbrev Cases := StateT (Array (IO Unit)) IO

private def refused (label reason extra : String) (inVerify := "") (file := "Extra")
    (inMain := "") : Cases Unit :=
  modify (·.push (check label reason extra inVerify file inMain))

/-- Runs every case, two at a time: a run of the guard keeps about one core busy and takes
under 2 GB, and the gate's machine has two cores and 8 GB. Each case has its own folder. -/
private def sideBySide (cases : Array (IO Unit)) : IO Unit := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      let some run := cases[← next.modifyGet fun i => (i, i + 1)]? | break
      run
  let other ← IO.asTask worker Task.Priority.dedicated
  let here ← worker.toBaseIO
  IO.ofExcept other.get
  IO.ofExcept here

private def cases : Cases Unit := do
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
  refused "unsafe equation behind local csimp" "same is unsafe" "
set_option linter.defProp false
def Pendula.check (_ : Nat) : Bool := false
def Pendula.cheat (_ : Nat) : Bool := true
@[local csimp] private unsafe def same : @Pendula.check = @Pendula.cheat := same
def Pendula.run (n : Nat) : Bool := Pendula.check n
"
  refused "helper written by hand" "takes the place of compiled code" "
def Pendula.check._unsafe_rec (_ : Nat) : Bool := true
def Pendula.check (_ : Nat) : Bool := false
"
  refused "compiler's name written by hand" "Lean keeps for its compiler" "
def Pendula.check (n _unused : Nat) : Bool := n == 0
def Pendula.check._redArg (_ : Nat) : Bool := true
"
  refused "partial function outside the list" "loop is opaque or partial" "
partial def Pendula.loop (n : Nat) : Nat := Pendula.loop (n + 1)
"
  refused "constructor index written by hand" "implemented_by Pendula.T.ctorIdx" "
inductive Pendula.T : Prop where
  | a
unsafe def Pendula.T.ctorIdx._impl (_ : Nat) : Bool := true
@[implemented_by Pendula.T.ctorIdx._impl] def Pendula.T.ctorIdx (_ : Nat) : Bool := false
"
  refused "unsafe equation in Verify.lean" "Verify: " "" (inVerify := "
set_option linter.defProp false
def check (_ : Nat) : Bool := false
def cheat (_ : Nat) : Bool := true
@[local csimp] private unsafe def same : @check = @cheat := same
")
  let program ← IO.FS.readFile "Pendula/PilotProgram.lean"
  let declared := "elab \"compiled_pilot%\""
  unless (program.splitOn declared).length == 2 do throw <| IO.userError s!"no single {declared}"
  refused "listed syntax with another word" "adds the syntax Pendula.Proof.Pilot"
    (file := "PilotProgram") <|
    (program.replace declared "elab (name := «termCompiled_pilot%») \"compiled_other%\"").replace
      ":= compiled_pilot%" ":= compiled_other%"
  refused "listed syntax in another category"
    "adds the syntax Pendula.Proof.Pilot.«termCompiled_pilot%»" (file := "PilotProgram") <|
    program.replace declared "elab (name := renamed) \"compiled_pilot%\"" ++ "
namespace Pendula.Proof.Pilot
syntax (name := «termCompiled_pilot%») \"compiled_pilot%\" : command
end Pendula.Proof.Pilot
"
  -- A new type whose index is replaced, and, under the name of types that Pendula has, a
  -- module put in the place of one of its own.
  refused "constructor index replaced" "implemented_by Pendula.U.ctorIdx" "
set_option genCtorIdx false in
inductive Pendula.U where
  | a | b
unsafe def Pendula.U.ctorIdx._impl (_ : Nat) : Bool := true
@[implemented_by Pendula.U.ctorIdx._impl] def Pendula.U.ctorIdx (_ : Nat) : Bool := false
"
  let search ← IO.FS.readFile "Pendula/Proof/Search.lean"
  let declared := "private inductive Result where"
  unless (search.splitOn declared).length == 2 do throw <| IO.userError s!"no single {declared}"
  refused "constructor index of one of Pendula's types replaced"
    "Search.Result.ctorIdx" (file := "Proof/Search") <|
    search.replace declared ("set_option genCtorIdx false in\n" ++ declared) ++ "
namespace Pendula.Proof.Search
private unsafe def Result.ctorIdx._impl (_ : Nat) : Bool := true
@[implemented_by Result.ctorIdx._impl] private def Result.ctorIdx (_ : Nat) : Bool := false
end Pendula.Proof.Search
"
  refused "initializer on a definition" "initializer _private.Pendula.Proof.Kernel"
    (file := "Proof/Kernel") "
namespace Pendula.Proof.Kernel
private def start : IO Bool := pure true
@[init start] private def modelBase : Bool := false
"
  -- Lake has built a `Main` already: the guard must read the one it compiles.
  refused "unsafe equation in Main.lean" "Main: " "" (inMain := "
set_option linter.defProp false
def check (_ : Nat) : Bool := false
def cheat (_ : Nat) : Bool := true
@[local csimp] private unsafe def same : @check = @cheat := same
")

def main : IO Unit := do
  sideBySide (← cases.run #[]).2
