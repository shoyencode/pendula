import Pendula.Proof.Search
import Pendula.Proof.Auto
import Pendula.Proof.Comparison
import Pendula.Snapshot
open Pendula.Proof
partial def build (width : Nat) (path : List Row) (f : Formula) (n : IO.Ref Nat) (cap : Nat) : IO Bool := do
  n.modify (· + 1)
  if (← n.get) > cap then return false
  if let .lit false := f then return true
  match (Search.search width (Tree.conj path)).1 with
  | .closed _ => return true
  | _ =>
    let some r := Auto.first f | return false
    if ← build width (r :: path) (Tree.subst r true f) n cap then build width (r.flip :: path) (Tree.subst r false f) n cap else return false
def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args[0]!
  for o in ← IO.ofExcept (obligations f) do
    for (l, q) in [("lostGuarantee(self)", Comparison.lostGuarantee o.model o.model)] do
      let n ← IO.mkRef 0; let t0 ← IO.monoMsNow
      let r ← build o.slots [] q n (args[1]!.toNat!)
      IO.println s!"{o.decl.name.text} slots={o.slots} {l}: closed={r} nodes={← n.get} {(← IO.monoMsNow) - t0}ms"
