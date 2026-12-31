import Pendula.Proof.Search
import Pendula.Proof.Auto
import Pendula.Snapshot
import Lean.CoreM
open Pendula.Proof Pendula.Front Lean

partial def build (width : Nat) (path : List Row) (f : Formula) (budget : IO.Ref Nat) : IO (Option (Tree × Nat)) := do
  if (← budget.get) == 0 then return none
  budget.modify (· - 1)
  if let .lit false := f then return some (.dead, 1)
  match (Search.search width (Tree.conj path)).1 with
  | .closed ws => return some (.closed (ws.headD []), 1)
  | _ =>
    let some r := Auto.first f | return none
    let some (y, a) ← build width (r :: path) (Tree.subst r true f) budget | return none
    let some (n, b) ← build width (r.flip :: path) (Tree.subst r false f) budget | return none
    return some (.split r y n, a + b + 1)

def toAuto : Tree → Auto
  | .dead => .dead | .closed ns => .closed ns | .split _ y n => .split (toAuto y) (toAuto n)
def lj (xs : List Nat) := "[" ++ ",".intercalate (xs.map toString) ++ "]"
def linj (l : Lin) := s!"\{\"bias\":{l.bias},\"coeff\":{lj l.coeff}}"
partial def json (rows : Bool) : Tree → String
  | .dead => "\"dead\"" | .closed ns => s!"\{\"closed\":{lj ns}}"
  | .split r y n => (if rows then s!"\{\"split\":\{\"row\":\{\"lhs\":{linj r.lhs},\"rhs\":{linj r.rhs}},\"yes\":" else "{\"split\":{\"yes\":") ++ json rows y ++ ",\"no\":" ++ json rows n ++ "}}"
partial def copies : Tree → Nat
  | .dead => 0 | .closed ns => ns.sum | .split _ y n => max (copies y) (copies n)
partial def depth : Tree → Nat
  | .dead | .closed _ => 1 | .split _ y n => 1 + max (depth y) (depth n)

def env0 : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.searchPathRef.modify (fun p => (System.FilePath.mk ".lake/build/lib/lean") :: p)
  Lean.importModules #[{module := `Pendula.Proof.Auto}] {} (trustLevel := 0)
def rfl' := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
def kernel (env : Environment) (goal : Expr) (thm : Name) (t : Expr) (steps : Nat := 20000000) : IO String := do
  let decl := Declaration.thmDecl {name := `goal, levelParams := [], type := mkApp (mkConst ``Formula.Empty) goal, value := mkApp3 (mkConst thm) goal t rfl'}
  let t0 ← IO.monoMsNow
  -- a dedicated thread starts from zero steps
  let task ← IO.asTask (prio := .dedicated) do
    match env.addDeclCore steps.toUSize 4096 decl none (doCheck := true) with
    | .ok _ => return "ok" | .error .deterministicTimeout => return "STEPS" | .error .deepRecursion => return "DEPTH"
    | .error .excessiveMemory => return "MEMORY" | .error _ => return "rejected"
  return s!"{← IO.ofExcept (← IO.wait task)} {(← IO.monoMsNow) - t0}ms"

def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args.head!
  let tasks ← IO.ofExcept (obligations f)
  let env ← env0
  for o in tasks do
    let m := toExpr o.model
    for (label, q, query) in [("violation", o.model.violation, ``Model.violation), ("unique", o.model.ambiguous, ``Model.ambiguous)] do
      let t0 ← IO.monoMsNow
      let some (t, nodes) ← build o.slots [] q (← IO.mkRef 20000) | IO.println s!"{o.decl.name.text} {label} open {(← IO.monoMsNow) - t0}ms"; continue
      let t1 ← IO.monoMsNow
      let goal := mkApp (mkConst query) m
      -- smallest step budget that passes, within 10 %
      let mut lo := 0; let mut hi := 20000000
      if args.contains "steps" then
        while hi - lo > hi / 10 do
          let mid := (lo + hi) / 2
          if (← kernel env goal ``Tree.empty (toExpr t) mid).startsWith "ok" then hi := mid else lo := mid
      IO.println s!"{o.decl.name.text} {label} nodes={nodes} depth={depth t} maxcopies={copies t} search={t1 - t0}ms bytes: rows={(json true t).length} norows={(json false t).length} steps<={hi} | tree {← kernel env goal ``Tree.empty (toExpr t)} | norows {← kernel env goal ``Auto.empty (toExpr (toAuto t))}"
