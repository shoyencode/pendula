import Pendula.Proof.Search
import Pendula.Proof.Auto
import Pendula.Snapshot
open Pendula.Proof
partial def build (w : Nat) (path : List Row) (f : Formula) : Option Tree := do
  if let .lit false := f then return .dead
  match (Search.search w (Tree.conj path)).1 with
  | .closed ws => return .closed (ws.headD [])
  | _ =>
    let r ← Auto.first f
    return .split r (← build w (r :: path) (Tree.subst r true f)) (← build w (r.flip :: path) (Tree.subst r false f))
def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args[0]!
  for o in ← IO.ofExcept (obligations f) do
    let q := o.model.violation
    let r : Row := ⟨.var 0, .const (2147483648 + 50)⟩
    IO.println s!"plain: {(build o.slots [] q).isSome}"
    match build o.slots [r] (Tree.subst r true q), build o.slots [r.flip] (Tree.subst r false q) with
    | some y, some n => IO.println s!"with one chosen split, half <= 50: check={Tree.check [] q (.split r y n)}"
    | _, _ => IO.println "chosen split: open"
