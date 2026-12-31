import Pendula.Proof.Search
import Pendula.Proof.Auto
import Pendula.Snapshot
import Lean.CoreM
open Pendula.Proof Pendula.Front Lean
partial def build (width : Nat) (path : List Row) (f : Formula) : Option Tree := do
  if let .lit false := f then return .dead
  match (Search.search width (Tree.conj path)).1 with
  | .closed ws => return .closed (ws.headD [])
  | _ =>
    let r ← Auto.first f
    return .split r (← build width (r :: path) (Tree.subst r true f)) (← build width (r.flip :: path) (Tree.subst r false f))
def env0 : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.searchPathRef.modify (fun p => (System.FilePath.mk ".lake/build/lib/lean") :: p)
  Lean.importModules #[{module := `Pendula.Proof.Auto}] {} (trustLevel := 0)
def rfl' := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
def kernel (env : Environment) (goal t : Expr) (steps : Nat := 20000000) : IO String := do
  let decl := Declaration.thmDecl {name := `goal, levelParams := [], type := mkApp (mkConst ``Formula.Empty) goal, value := mkApp3 (mkConst ``Tree.empty) goal t rfl'}
  let t0 ← IO.monoMsNow
  let r := match env.addDeclCore steps.toUSize 4096 decl none (doCheck := true) with
    | .ok _ => "ok" | .error .deterministicTimeout => "STEPS" | .error .deepRecursion => "DEPTH"
    | .error .excessiveMemory => "MEMORY" | .error _ => "rejected"
  return s!"{r} {(← IO.monoMsNow) - t0}ms"
def rss : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  return ((s.splitOn "\n").filter (·.startsWith "VmHWM")).headD ""
def junk (k : Nat) : Row := ⟨.const k, .const (k+1)⟩
-- a comb of irrelevant splits ending in the real proof on every true side
def comb (real : Tree) : Nat → Tree
  | 0 => real | n+1 => .split (junk n) (comb real n) (.closed [1])
def full (real : Tree) : Nat → Tree
  | 0 => real | n+1 => .split (junk n) (full real n) (full real n)
def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args[0]!
  let mode := args[1]!; let k := args[2]!.toNat!
  let some o := (← IO.ofExcept (obligations f)).getLast? | return
  let env ← env0
  let goal := mkApp (mkConst ``Model.ambiguous) (toExpr o.model)
  let some t := build o.slots [] o.model.ambiguous | IO.println "open"
  if mode == "same" then
    for i in [:k] do IO.println s!"repeat {i}: {← kernel env goal (toExpr t)}"
  else if mode == "steps" then
    let try' := fun (s : Nat) => (do let r ← IO.wait (← IO.asTask (prio := .dedicated) (kernel env goal (toExpr t) s)); IO.ofExcept r : IO String)
    let mut lo := 0; let mut hi := 20000000
    while hi - lo > hi / 10 do
      let mid := (lo + hi) / 2
      if (← try' mid).startsWith "ok" then hi := mid else lo := mid
    IO.println s!"steps needed <= {hi}"
  else if mode == "weight" then
    -- one honest-looking leaf with a huge weight
    IO.println s!"weight {k}: {← kernel env goal (toExpr (Tree.split (junk 0) (Tree.closed [k]) (Tree.closed [1])))}"
  else if mode == "comb" then IO.println s!"comb {k}: {← kernel env goal (toExpr (comb t k))}"
  else IO.println s!"full {k}: {← kernel env goal (toExpr (full t k))}"
  IO.println (← rss)
