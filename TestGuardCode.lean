import Lean

/-!
Guard on what runs and on what the kernel accepted, for the two checkers. The
axiom guards see neither code that runs in place of the code that is proven, nor a
declaration added without the kernel, nor a syntax that empties a guard.

This file imports only Lean: the modules of Pendula are loaded as data, so none of
their syntax, attributes or initializers is active here. It reads the `.olean`
files, so build first (`lake build Pendula VerifyPendula`). The entry files of the
checkers, `Main.lean` and `Verify.lean`, are compiled here and read in the same way.

1. A declaration is an ordinary one, or one that a list below allows by name: no
   `axiom`, `unsafe`, `partial` or `opaque`, and no `implemented_by`. No name is one
   that Lean's compiler gives to its own code. A module may not run other code than
   its definitions say (`extern`, `csimp`, `export`, `init`) or add syntax beyond the
   list: it may only hold the extensions listed, and a new kind of attribute fails here
   until it is looked at.
2. The official checker's theorems use no axiom at all.
3. No declaration, private ones included, rests on an axiom beyond the three standard
   ones: `sorry` is one. Lean's kernel then checks every module again (`leanchecker`),
   for a declaration that was added without it.
4. A second kernel, `nanoda`, written separately from Lean's, checks every public
   declaration of Pendula and what each one rests on, with the three standard
   axioms only.

It does not see a change to ordinary code that no theorem is about, code that runs
while the project is built, or a change to the checks themselves.
-/

open Lean

/-- Environment extensions that change neither the code that runs nor what a text means. -/
private def plainExtensions : List String := [
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
  "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.impureSigExt", "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.monoTypeExt", "Lean.Compiler.LCNF.specExtension",
  "Lean.Compiler.inlineAttrs", "Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.Term.elabAsElim",
  "Lean.Elab.WF.eqnInfoExt", "Lean.IR.declMapExt", "Lean.Meta.Grind.grindExt",
  "Lean.Meta.Match.Extension.extension", "Lean.Meta.completionBlackListExt",
  "Lean.Meta.congrKindsExt", "Lean.Meta.funIndInfoExt", "Lean.Meta.instanceExtension",
  "Lean.Meta.instanceExtension.moduleSummary", "Lean.Meta.matcherLikeExt",
  "Lean.Meta.simpExtension", "Lean.Meta.simpExtension.moduleSummary",
  "Lean.Meta.structuralRecArgPosExt", "Lean.auxRecExt", "Lean.backwardDefeqAttr",
  "Lean.declRangeExt", "Lean.defeqAttr", "Lean.deprecatedModuleExt", "Lean.docStringExt",
  "Lean.noConfusionExt", "Lean.projectionFnInfoExt", "Lean.protectedExt", "recExt",
  "reducibilityCore",
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses",
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
  "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
  "_private.Lean.Namespace.0.Lean.namespacesExt",
  "_private.Lean.Structure.0.Lean.structureExt",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"]

/-- Extensions whose entries are looked at one by one. -/
private def checkedExtensions : List String := [
  "Lean.Compiler.implementedByAttr", "Lean.regularInitAttr", "Lean.Parser.parserExtension",
  "Lean.Elab.macroAttribute", "Lean.Elab.Term.termElabAttribute"]

/-- The syntax that Pendula's proofs add for each other. -/
private def syntaxKinds : List String := [
  "Pendula.Proof.Pilot.«termCompiled_pilot%»",
  "Pendula.Front.«termReduced%_»",
  "Pendula.Proof.Pilot.Witness.tacticOpen_fn__",
  "Pendula.Proof.Pilot.Witness.«termPilot_private%_»",
  "Pendula.Proof.Pilot.Witness.«termPilot_unfold%_»"]

/-- The one initializer: the official checker's cache of its base environment. -/
private def initializers : List String :=
  ["_private.Pendula.Proof.Kernel.0.Pendula.Proof.Kernel.modelBase"]

/-- Recursion with no proof that it ends (`partial def`), which the kernel reads as an
unknown value of its type: no theorem can say what such a function returns. They read,
compile, compare, run and print programs, and write the goals to prove, where the depth
of the input is the only limit. The `modelBase` one is the initializer above. -/
private def opaques : List String := [
  "Pendula.Front.Tree.render",
  "_private.Pendula.Parser.0.Pendula.Front.projected",
  "_private.Pendula.Parser.0.Pendula.Front.atom",
  "_private.Pendula.Parser.0.Pendula.Front.literal",
  "_private.Pendula.Parser.0.Pendula.Front.expr",
  "_private.Pendula.Compiler.0.Pendula.Front.lower",
  "Pendula.Proof.instToExprSym.toExpr",
  "_private.Pendula.Proof.Reader.0.Pendula.Proof.Reader.term",
  "_private.Pendula.Proof.Semantics.0.Pendula.Proof.implementation",
  "_private.Pendula.Proof.Semantics.0.Pendula.Proof.clauses",
  "_private.Pendula.Proof.Semantics.0.Pendula.Proof.evaluate",
  "_private.Pendula.Proof.Semantics.0.Pendula.Proof.arguments",
  "Pendula.Diagnostics.valueJson",
  "_private.Pendula.Render.0.Pendula.Diagnostics.variableNames",
  "_private.Pendula.Proof.Kernel.0.Pendula.Proof.Kernel.modelBase",
  "Pendula.Proof.Pilot.instToExprTy.toExpr",
  "Pendula.Proof.Pilot.instToExprValue.toExpr",
  "Pendula.Proof.Pilot.instToExprTree.toExpr"]

/-- Types with many constructors: Lean itself replaces their constructor index by a
faster `unsafe` function (`ctorIdx._impl`, through `implemented_by`). -/
private def indexedTypes : List String := [
  "Pendula.Front.Op",
  "Pendula.Front.Value",
  "Pendula.Front.Ty",
  "Pendula.Proof.Formula",
  "Pendula.Proof.Flow",
  "Pendula.Proof.Exit",
  "Pendula.Proof.Sym",
  "Pendula.Proof.Evidence",
  "Pendula.Proof.Verdict",
  "Pendula.Diagnostics.Language",
  "Pendula.Command.Output",
  "_private.Pendula.Proof.Search.0.Pendula.Proof.Search.Result"]

private def indexedType (name : Name) : Bool := indexedTypes.contains name.toString

/-- A name part with a leading `_` that Lean writes into declarations. The others are
for the compiler's own code (`_redArg`, `_boxed`, `_lam_0`, `_closed_0`...): a
declaration of that name takes the place of that code, with no error. -/
private def writtenByLean (part : String) : Bool :=
  ["_@", "_arg_pusher", "_default", "_f", "_flat_ctor", "_hyg", "_hygCtx", "_impl",
    "_mutual", "_private", "_sizeOf_inst", "_sunfold", "_unary", "_unsafe_rec"].contains part ||
  part.startsWith "_aux_" ||
  ["_proof_", "_simp_", "_sizeOf_", "_sparseCasesOn_"].any fun stem =>
    part.startsWith stem &&
      (((part.drop stem.length).toString.splitOn "_").all fun n => n.isNat || n == "eq")

private def reservedPart : Name → Bool
  | .str parent part => (part.startsWith "_" && !writtenByLean part) || reservedPart parent
  | .num parent _ => reservedPart parent
  | .anonymous => false

/-- Why a declaration is refused: whatever is not ordinary and not allowed by name. -/
private def refusal (name : Name) (info : ConstantInfo) : Option String :=
  -- `f._unsafe_rec` is the code that runs for `f`. Lean writes it, as `partial`, for a
  -- recursive `f`. Written by hand, it replaces the code of any `f`.
  let helper := name matches .str _ "_unsafe_rec"
  if reservedPart name then some "has a name that Lean keeps for its compiler"
  else if helper && !info.isPartial then some "takes the place of compiled code"
  else match info with
    | .axiomInfo _ => some "is an axiom"
    | .quotInfo _ => some "is a quotient primitive"
    | .opaqueInfo value =>
      if !value.isUnsafe && opaques.contains name.toString then none else some "is opaque or partial"
    | _ =>
      if info.isUnsafe then
        match name with
        | .str (.str type "ctorIdx") "_impl" => if indexedType type then none else some "is unsafe"
        | _ => some "is unsafe"
      else if info.isPartial && !helper then some "is partial"
      else none

private partial def modulesOf (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out := out ++ (← modulesOf entry.path (pre.str entry.fileName))
    else if entry.path.extension == some "lean" then
      out := out.push (pre.str (entry.path.fileStem.getD ""))
  return out

/-- The files that start a checker, outside `Pendula/`. -/
private def entryFiles : List Name := [`Main, `Verify]

private def ofPendula (name : Name) : Bool :=
  (`Pendula).isPrefixOf name || name == `VerifyPendula || entryFiles.contains name

private def keyed (module : Name) (entries : Array (ScopedEnvExtension.Entry
    KeyedDeclsAttribute.OLeanEntry)) : Array String :=
  entries.filterMap fun
    | .global e | .scoped _ e =>
      -- A private kind is one that the module declares for itself, with `local`.
      if isPrivateName e.key || syntaxKinds.contains e.key.toString then none
      else some s!"{module} gives syntax {e.key} a meaning"

private def codeFailures (env : Environment) : Array String := Id.run do
  let mut bad : Array String := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]
    unless ofPendula module do continue
    let data := env.header.moduleData[i]!
    for imported in data.imports do
      unless ofPendula imported.module ||
          [`Init, `Std, `Lean].contains imported.module.getRoot do
        bad := bad.push s!"{module} imports {imported.module}, which this guard does not read"
    for (extension, entries) in data.entries do
      unless entries.isEmpty || plainExtensions.contains extension.toString ||
          checkedExtensions.contains extension.toString do
        bad := bad.push s!"{module} uses {extension}"
    for name in data.constNames do
      if let some info := env.find? name then
        if let some reason := refusal name info then bad := bad.push s!"{module}: {name} {reason}"
      if let some target := Compiler.getImplementedBy? env name then
        unless name matches .str _ "ctorIdx" && indexedType name.getPrefix &&
            target == name.str "_impl" do
          bad := bad.push s!"implemented_by {name} {target}"
    for (name, _) in regularInitAttr.ext.getModuleEntries env i do
      unless initializers.contains name.toString do bad := bad.push s!"initializer {name}"
    bad := bad ++ keyed module (Elab.macroAttribute.ext.ext.getModuleEntries env i)
    bad := bad ++ keyed module (Elab.Term.termElabAttribute.ext.ext.getModuleEntries env i)
    for entry in Parser.parserExtension.ext.getModuleEntries env i do
      match entry with
      | .global (.parser _ name ..) | .scoped _ (.parser _ name ..) =>
        unless syntaxKinds.contains name.toString do
          bad := bad.push s!"{module} adds the syntax {name}"
      | .global (.category name ..) | .scoped _ (.category name ..) =>
        bad := bad.push s!"{module} adds the syntax category {name}"
      | _ => pure ()
  return bad

private def officialTheorems : List Name := [
  `Pendula.Proof.Flow.evalQuery, `Pendula.Proof.Model.inhabited, `Pendula.Proof.Model.correct,
  `Pendula.Proof.Model.defined, `Pendula.Proof.Model.unique, `Pendula.Proof.Model.strict,
  `Pendula.Proof.Lin.evalAdd, `Pendula.Proof.Lin.impossible, `Pendula.Proof.Formula.closed]

private def publicNames (env : Environment) : Array String := Id.run do
  let mut names := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless ofPendula env.header.moduleNames[i] do continue
    for name in env.header.moduleData[i]!.constNames do
      -- A name with a number in it cannot be passed on a command line. `nanoda` reads no
      -- `unsafe` or `partial` code, which no theorem can rest on.
      let checkable := (env.find? name).any fun info => !info.isUnsafe && !info.isPartial
      if checkable && !isPrivateName name && !name.components.any (· matches .num ..) then
        names := names.push name.toString
  return names

/-- The axioms that the declarations of Pendula rest on, beyond the three standard ones,
each with one declaration that reaches it. Private declarations count: what runs can
depend on them, through a `local csimp` lemma for example. -/
private def otherAxioms (env : Environment) : Array String := Id.run do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameHashSet := {}
  let mut todo : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless ofPendula env.header.moduleNames[i] do continue
    todo := todo ++ env.header.moduleData[i]!.constNames.map fun name => (name, name)
  let mut bad : Array String := #[]
  while !todo.isEmpty do
    let (name, root) := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    if info matches .axiomInfo _ then
      unless allowed.contains name do bad := bad.push s!"{root} rests on {name}"
    for used in info.getUsedConstantsAsSet do
      unless seen.contains used do todo := todo.push (used, root)
  return bad

/-- Lean's kernel again, on every declaration of these modules, private ones included. -/
private def replayAll (path : String) (modules : Array Name) : IO Unit := do
  let out ← IO.Process.output {
    cmd := ((← findSysroot) / "bin" / "leanchecker").toString, args := modules.map (·.toString)
    env := #[("LEAN_PATH", some path)] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"leanchecker: {(out.stdout ++ out.stderr).take 2000}"

private def secondKernel (modules : Array Name) (names : Array String) : IO Unit := do
  let bin := (← findSysroot) / "bin"
  IO.FS.withTempDir fun dir => do
    let exported := dir / "export.ndjson"
    let out ← IO.Process.output {
      cmd := (bin / "leanexport").toString
      args := modules.map (·.toString) ++ #["--"] ++ names }
    unless out.exitCode == 0 do throw <| IO.userError s!"leanexport: {out.stderr.take 2000}"
    IO.FS.writeFile exported out.stdout
    let config := dir / "nanoda.json"
    IO.FS.writeFile config <| (Json.mkObj [
      ("export_file_path", exported.toString), ("use_stdin", false), ("num_threads", (4 : Nat)),
      ("permitted_axioms", toJson ["propext", "Classical.choice", "Quot.sound"]),
      ("unpermitted_axiom_hard_error", true), ("nat_extension", true),
      ("string_extension", true), ("print_success_message", true)]).compress
    let checked ← IO.Process.output {
      cmd := (bin / "nanoda_bin").toString, args := #[config.toString] }
    unless checked.exitCode == 0 do
      throw <| IO.userError s!"nanoda: {(checked.stdout ++ checked.stderr).take 2000}"
    IO.println s!"Second kernel: {checked.stdout.trimAscii}"

run_cmd do
  initSearchPath (← findSysroot)
  let mut modules ← modulesOf "Pendula" `Pendula
  -- K/2's command arrives on `main` after this guard does.
  if ← System.FilePath.pathExists "VerifyPendula.lean" then modules := modules.push `VerifyPendula
  IO.FS.withTempDir fun dir => do
    let lean := ((← findSysroot) / "bin" / "lean").toString
    for file in entryFiles do
      let out ← IO.Process.output {
        cmd := lean, args := #["-o", (dir / s!"{file}.olean").toString, s!"{file}.lean"] }
      unless out.exitCode == 0 do throwError "{file}.lean does not build: {out.stdout}{out.stderr}"
    searchPathRef.modify (· ++ [dir])
    let path := System.SearchPath.toString (← searchPathRef.get)
    let mut failures : Array String := #[]
    -- One entry file at a time, K/2's command among them: each declares a `main`.
    let library := modules.filter (· != `VerifyPendula)
    for file in entryFiles ++ modules.toList.filter (· == `VerifyPendula) do
      let env ← importModules (library.push file |>.map ({ module := · })) {} (loadExts := false)
      for failure in codeFailures env ++ otherAxioms env do
        unless failures.contains failure do failures := failures.push failure
    let env ← importModules (modules.map ({ module := · })) {} (loadExts := false)
    for name in officialTheorems do
      let axioms ← withEnv env (collectAxioms name)
      unless (env.find? name matches some (.thmInfo _)) && axioms.isEmpty do
        failures := failures.push s!"{name} is missing or uses an axiom: {axioms.toList}"
    unless failures.isEmpty do throwError "Code guard:\n{"\n".intercalate failures.toList}"
    replayAll path modules
    for file in entryFiles do replayAll path #[file]
    secondKernel modules (publicNames env)
    logInfo m!"Code guard: {modules.size} modules, nothing replaced."
