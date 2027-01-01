import Pendula.Proof.Report
import Lean.Util.CollectAxioms
import Lean.CoreM

set_option autoImplicit false

namespace Pendula.Proof.Kernel

open Lean

-- Each import maps compacted regions for the lifetime of the process.
-- Share only the pristine model, never the declarations of a proof. Beside it, Lean's
-- small allocations made by the checks of the current run; `environment` starts a run.
private initialize modelBase : Std.Mutex (Option (SearchPath × Environment) × Nat) ←
  Std.Mutex.new (none, 0)

-- The kernel counts `maxKernelSteps` per thread and never resets that count: a check
-- on a thread of its own gets the whole limit, whatever was checked before. The run
-- stays bounded: past `maxRunAllocations` it ends, at most one check later, and its
-- KERNEL_STEPS drops every result of the run.
private def isolated {α : Type} (check : Control α) : Control α := do
  let task ← IO.asTask (prio := .dedicated) do
    let before ← IO.getNumHeartbeats
    let result ← check.run
    return (result, (← IO.getNumHeartbeats) - before)
  let (result, used) ← liftM (IO.ofExcept task.get : IO (Except Failure α × Nat))
  let value ← ExceptT.mk (pure result)
  let total ← modelBase.atomically (modifyGet fun (base, n) => (n + used, (base, n + used)))
  if total > maxRunAllocations then block "KERNEL_STEPS"
  return value

/-- The allocations counted against `maxRunAllocations` since the run started. Only the producer
of certificates reads them (`fitted`, `Comparison.lean`). -/
def runUsed : IO Nat := modelBase.atomically do return (← get).2

def environment : IO Environment := do
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw <| IO.userError "INDETERMINATE: TOOLCHAIN_MISMATCH"
  let interpreter := ["lean", "lean.exe"].contains ((← IO.appPath).fileName.getD "")
  let buildDir ← Lean.getBuildDir
  let sysroot ← if interpreter then pure buildDir else
    try Lean.findSysroot
    catch e => throw <| IO.userError s!"TOOLCHAIN_UNAVAILABLE: {e}"
  let cwd ← IO.currentDir
  let build := if interpreter then cwd / ".lake" / "build" else buildDir
  let paths := (← Lean.getBuiltinSearchPath sysroot) ++ [build / "lib" / "lean"]
  modelBase.atomically do
    modify fun (cached, _) => (cached, 0)
    if let some (roots, base) := (← get).1 then
      unless roots == paths do throw <| IO.userError "INDETERMINATE: TOOLCHAIN_CHANGED"
      return base
    let previous ← Lean.searchPathRef.get
    try
      -- Neither the candidate nor its directory participates in import resolution.
      Lean.searchPathRef.set paths
      let base ← Lean.importModules #[{module := `Pendula.Proof.Model}, {module := `Pendula.Proof.Split}] {} (trustLevel := 0)
      set (some (paths, base), 0)
      return base
    finally
      Lean.searchPathRef.set previous

private def submit (env : Environment) (name : Name) (ty proof : Expr) : Control Environment := do
  let decl := Declaration.thmDecl {name, levelParams := [], type := ty, value := proof}
  match env.addDeclCore maxKernelSteps.toUSize maxKernelDepth.toUSize decl none (doCheck := true) with
  | .error .deterministicTimeout => block "KERNEL_STEPS"
  | .error .deepRecursion => block "KERNEL_DEPTH"
  | .error .excessiveMemory => block "KERNEL_MEMORY"
  | .error .interrupted => block "KERNEL_INTERRUPTED"
  | .error _ => rejectCertificate s!"KERNEL_TERM {name}"
  | .ok checked =>
    let (axs, _) ← (collectAxioms (m := CoreM) name).toIO
      {fileName := "Pendula K/2", fileMap := default} {env := checked}
    unless axs.isEmpty do rejectCertificate s!"AXIOMS_FORBIDDEN {axs}"
    return checked

-- The kernel, not the search procedure, must reduce the entire side condition
-- to true before this term can have the requested type.
private def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def establish (env : Environment) (name : Name) (width : Nat)
    (formula : Formula) (goal : Expr) (answer : Evidence) : Control Environment := do
  match answer with
  | .unknown => return env
  | .witness values =>
    unless witnessShape width values do
      rejectCertificate "WITNESS_SHAPE"
    submit env name (mkApp2 (mkConst ``Formula.Witness) goal (toExpr values)) trueRefl
  | .closed ws =>
    unless formula.bounded do block "BRANCH_LIMIT"
    unless admissibleWeights (formula.branches true) ws do rejectCertificate "WEIGHTS_SHAPE"
    let proof := mkApp3 (mkConst ``Formula.closed) goal (toExpr ws) trueRefl
    submit env name (mkApp (mkConst ``Formula.Empty) goal) proof
  | .split tree ws =>
    unless treesFit [answer] && (splitWork tree formula maxSplitWork).isSome do
      block "BRANCH_LIMIT"
    let some paths := Split.paths [] formula tree | rejectCertificate "SPLIT_SHAPE"
    unless admissibleWeights paths ws do rejectCertificate "WEIGHTS_SHAPE"
    -- The kernel splits the goal itself, and must find exactly these paths.
    let listed := mkApp2 (mkConst ``Eq.refl [.succ .zero])
      (toTypeExpr (Option Formula.Branches)) (toExpr (some paths))
    let proof := mkApp6 (mkConst ``Split.closed) goal (toExpr tree) (toExpr paths) (toExpr ws)
      listed trueRefl
    submit env name (mkApp (mkConst ``Formula.Empty) goal) proof

-- For comparisons the caller reconstructs the relation between the two models.
def compareEvidence (base : Environment) (width : Nat) (q : Formula) (e : Evidence) :
    Control Unit := isolated do
  discard <| establish base `comparisonEvidence width q (toExpr q) e

-- The four roots and their polarities come exclusively from the local model.
-- A witness of a violation is useful evidence, but never a proof of correctness.
def replay (base : Environment) (o : Obligation) (r : Record) : Control Bool := isolated do
  if o.tableProfile && o.slots > maxSlots then
    let .unknown := r.domain | block "INPUT_LIMIT" r.name
    let .unknown := r.violation | block "INPUT_LIMIT" r.name
    let .unknown := r.undefinedPost | block "INPUT_LIMIT" r.name
    let .unknown := r.ambiguous | block "INPUT_LIMIT" r.name
    unless r.alternative.isNone do rejectCertificate "ALTERNATIVE_SHAPE"
    return false
  unless treesFit r.answers do block "BRANCH_LIMIT" r.name
  let m := toExpr o.model
  let mut env ← establish base `domainEvidence o.slots o.model.domain
    (mkApp (mkConst ``Model.domain) m) r.domain
  let mut strict := true
  if let .witness v := r.domain then
    env ← submit env `nonemptyDomain (mkApp (mkConst ``Model.InhabitedDomain) m)
      (mkApp3 (mkConst ``Model.inhabited) m (toExpr v) (mkConst `domainEvidence))
  else
    strict := false
  for (q, answer, query, claim, lemmaName, root) in [
    (o.model.violation, r.violation, ``Model.violation, ``Model.Correct, ``Model.correct, `total),
    (o.model.undefinedPost, r.undefinedPost, ``Model.undefinedPost, ``Model.Defined, ``Model.defined, `definedPost),
    (o.model.ambiguous, r.ambiguous, ``Model.ambiguous, ``Model.Unique, ``Model.unique, `uniqueResult)
  ] do
    let evidence := Name.str root "evidence"
    env ← establish env evidence o.slots q (mkApp (mkConst query) m) answer
    if answer.isClosed then
      env ← submit env root (mkApp (mkConst claim) m)
        (mkApp2 (mkConst lemmaName) m (mkConst evidence))
    else
      strict := false
  match o.alternative r.violation, r.alternative with
  | some goal, some answer =>
    discard <| establish env `allowedResult o.slots goal (toExpr goal) answer
  | none, none => pure ()
  | _, _ => rejectCertificate "ALTERNATIVE_SHAPE"
  if strict then
    let proof := mkApp5 (mkConst ``Model.strict) m (mkConst `nonemptyDomain) (mkConst `total)
      (mkConst `definedPost) (mkConst `uniqueResult)
    discard <| submit env `strictRoot (mkApp (mkConst ``Model.Strict) m) proof
  return strict

end Pendula.Proof.Kernel
