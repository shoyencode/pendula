import Pendula.Proof.Search
import Pendula.Proof.Tree
import Pendula.Snapshot
import Lean.Util.CollectAxioms
import Lean.CoreM
open Pendula.Proof Pendula.Front Lean

partial def firstAtom : Formula → Option Row
  | .lit _ => none
  | .test r => some r
  | .neg a => firstAtom a
  | .both a b | .either a b => firstAtom a <|> firstAtom b

partial def build (width : Nat) (path : List Row) (f : Formula) : Option (Tree × Nat) := do
  if let .lit false := f then return (.dead, 1)
  match (Search.search width (Tree.conj path)).1 with
  | .closed ws => return (.closed (ws.headD []), 1)
  | _ =>
    let r ← firstAtom f
    let (y, a) ← build width (r :: path) (Tree.subst r true f)
    let (n, b) ← build width (r.flip :: path) (Tree.subst r false f)
    return (.split r y n, a + b + 1)

def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args.head!
  let tasks ← IO.ofExcept (obligations f)
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.searchPathRef.modify (fun p => (System.FilePath.mk ".lake/build/lib/lean") :: p)
  let env ← Lean.importModules #[{module := `Pendula.Proof.Tree}] {} (trustLevel := 0)
  for o in tasks do
    let m := toExpr o.model
    for (label, q, query) in [("violation", o.model.violation, ``Model.violation),
        ("defined", o.model.undefinedPost, ``Model.undefinedPost), ("unique", o.model.ambiguous, ``Model.ambiguous)] do
      let start ← IO.monoMsNow
      let some (t, nodes) := build o.slots [] q
        | IO.println s!"  {o.decl.name.text} {label}: not closed (a counterexample, or a case the integer search cannot settle) search={(← IO.monoMsNow) - start}ms"
      let mid ← IO.monoMsNow
      let goal := mkApp (mkConst query) m
      let proof := mkApp3 (mkConst ``Tree.empty) goal (toExpr t)
        (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
      let decl := Declaration.thmDecl {name := `goal, levelParams := [], type := mkApp (mkConst ``Formula.Empty) goal, value := proof}
      let mut verdict := ""
      for steps in [20000000, 4000000000] do
        let t0 ← IO.monoMsNow
        match env.addDeclCore steps.toUSize 4096 decl none (doCheck := true) with
        | .ok checked =>
          let (axs, _) ← (collectAxioms (m := CoreM) `goal).toIO
            {fileName := "probe", fileMap := default} {env := checked}
          verdict := s!"proved within {steps} steps, kernel={(← IO.monoMsNow) - t0}ms axioms={axs.size}"
          break
        | .error .deterministicTimeout => verdict := verdict ++ s!"over {steps} steps; "
        | .error .deepRecursion => verdict := verdict ++ s!"KERNEL_DEPTH; "; break
        | .error _ => verdict := verdict ++ s!"kernel rejected; "; break
      IO.println s!"  {o.decl.name.text} {label}: tree nodes={nodes} search={mid - start}ms {verdict}"
      (← IO.getStdout).flush
