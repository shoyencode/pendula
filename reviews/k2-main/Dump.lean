import Lean
/-! Prints every Pendula constant that is not auto-generated-numbered: kind, name, hash of type and of value,
and axioms of the main theorems. Usage: lake env lean --run Dump.lean MODULE... -/
open Lean
def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules ((mods.map fun m => ({module := m.toName} : Import)).toArray) {} (loadExts := false)
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`Pendula).isPrefixOf m || m == `VerifyPendula do continue
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | continue
      let kind := match c with | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let v : UInt64 := match c with | .thmInfo _ => (0 : UInt64) | _ => ((c.value? (allowOpaque := true)).map fun (e : Expr) => e.hash).getD 0
      IO.println s!"{kind}\t{(toString n).replace "\n" " "}\t{c.type.hash}\t{v}"
  for t in [`Pendula.Proof.Pilot.pilotSound, `Pendula.Proof.Pilot.pilotFacts, `Pendula.Proof.Pilot.pilotVerdict, `Pendula.Proof.Pilot.pilotVerified, `Pendula.Proof.Pilot.pilotCompared, `Pendula.Proof.Pilot.pilotComparisonVerdict, `Pendula.Proof.Pilot.pilotLoaded, `Pendula.Proof.inventory, `Pendula.Proof.Pilot.pilotSound_of_links,`Pendula.Proof.Model.strict] do
    if env.contains t then
      let mut seen : NameSet := {}
      let mut todo := [t]
      let mut axs := #[]
      while !todo.isEmpty do
        let n := todo.head!
        todo := todo.tail!
        if seen.contains n then continue
        seen := seen.insert n
        let some c := env.find? n | continue
        if c matches .axiomInfo _ then axs := axs.push n
        todo := c.getUsedConstantsAsSet.toList ++ todo
      IO.println s!"AX {t} {axs}"
