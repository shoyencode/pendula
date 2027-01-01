import Study.Reading
import Std.Data.HashSet

/-! Differential test of the old and the new reading (issue 69). Study only.

`lake env lean --run Difftest.lean MODE INPUTS SNAPSHOT...`, MODE `join` or `named`.
For each function and random input: same exit of the four flows, same truth of the four
formulas, the definitions hold, and no named slot can take a neighbouring value. -/

open Pendula.Front Pendula.Proof

def showValue (v : Assignment) : Sym → String
  | .num n => toString (n.value v)
  | .flag f => toString (f.eval v)
  | .success x => "ok " ++ showValue v x
  | .failure t => s!"error {t}"
  | .record name fields => name ++ " {" ++ go fields ++ "}"
  | .table name t =>
    let entry := fun (e : SymbolicEntry) => s!"({e.key.value v},{e.quantite.value v},{e.titulaire.value v})"
    s!"{name} {t.length.eval v} {entry t.first} {entry t.second}"
where
  go : List (String × Sym) → String
    | [] => ""
    | (k, x) :: rest => k ++ ": " ++ showValue v x ++ "; " ++ go rest

def showExit (sites : Array Issue) (v : Assignment) : Exit → String
  | .returned s => showValue v s
  | .outside => "outside"
  | .fault i =>
    match sites[i]? with
    | some s => s!"fault {s.tag} {s.detail} {s.owner} {s.clause.map (·.text)} {s.location.map fun t => (t.text, t.line, t.column)}"
    | none => s!"fault without site {i}"

-- The named slots, each computed from the earlier ones.
def extend (base : Nat) (extra : Nat) (defs : List Pendula.Study.Def) (v : Assignment) : Assignment :=
  defs.foldl (init := v.take base ++ List.replicate extra 0) fun w d =>
    match d with
    | .number slot offset g a b =>
      let n := if g.eval w then a else b
      w.set slot (n.value w + Int.ofNat offset).toNat
    | .flag slot f => w.set slot (if f.eval w then 1 else 0)

-- The constants that the program compares with, read on the guards of the flows only: the
-- formulas of the goals can have millions of nodes.
def constantsOf (acc : Std.HashSet Nat) : Formula → Std.HashSet Nat
  | .lit _ => acc
  | .test r => (acc.insert r.lhs.bias).insert r.rhs.bias
  | .neg a => constantsOf acc a
  | .both a b | .either a b => constantsOf (constantsOf acc a) b

def guards (acc : Std.HashSet Nat) : Flow → Std.HashSet Nat
  | .stop _ => acc
  | .branch g y n => guards (guards (constantsOf acc g) y) n
  | .restrict g y => guards (constantsOf acc g) y

-- Small values, the limits of an I32 and the constants that the program compares with.
def draw (gen : StdGen) (pool : Array Nat) (count : Nat) : Assignment × StdGen := Id.run do
  let mut g := gen
  let mut out := []
  for _ in [:count] do
    let (kind, g1) := randNat g 0 9
    let (i, g2) := randNat g1 0 (pool.size - 1)
    let (d, g3) := randNat g2 0 4
    let (any, g4) := randNat g3 0 4294967295
    g := g4
    let x := if kind < 3 then d % 2 else if kind < 5 then 2147483648 + d - 2
      else if kind < 9 then min (pool[i]! + d - 2) 4294967295 else any
    out := x :: out
  return (out, g)

def goals : List (String × (Model → Formula)) :=
  [("domain", Model.domain), ("violation", Model.violation),
   ("defined", Model.undefinedPost), ("unique", Model.ambiguous)]

structure Tally where
  functions : Nat := 0
  changed : Nat := 0
  named : Nat := 0
  inputs : Nat := 0
  inDomain : Nat := 0
  faults : Nat := 0
  trueGoals : Nat := 0
  refusedOld : Nat := 0
  refusedNew : Nat := 0
  differences : Nat := 0

def main (args : List String) : IO Unit := do
  let mode :: count :: dirs := args | throw <| IO.userError "MODE INPUTS SNAPSHOT..."
  let names := mode == "named"
  let count := count.toNat!
  let mut t : Tally := {}
  let mut gen := mkStdGen 69
  for dir in dirs do
    let f ← Pendula.Snapshot.reopen dir
    let old := obligations f
    let new := Pendula.Study.read true names f
    let (old, new) ← match old, new with
      | .ok o, .ok n => pure (o, n)
      | .error _, .ok _ => t := {t with refusedOld := t.refusedOld + 1}; continue
      | .ok _, .error e =>
        IO.println s!"DIFFERENCE {dir}: only the new reading refuses: {e}"
        t := {t with refusedNew := t.refusedNew + 1, differences := t.differences + 1}; continue
      | .error _, .error _ => t := {t with refusedOld := t.refusedOld + 1, refusedNew := t.refusedNew + 1}; continue
    for o in old do
      let some n := new.find? (·.name == o.decl.name.text)
        | throw <| IO.userError s!"missing {o.decl.name.text}"
      if o.notBuilt then continue
      let base := o.decl.totalSlots
      t := {t with functions := t.functions + 1, named := t.named + n.extra,
                   changed := t.changed + (if n.steps < (Pendula.Study.read false false f).toOption.elim 0
                     (fun l => (l.find? (·.name == n.name)).elim 0 (·.steps)) then 1 else 0)}
      let start : Std.HashSet Nat := Std.HashSet.ofList [0, 2147483648, 4294967295]
      let pool := ([o.model.entry, o.model.checkedBody, o.model.left, o.model.right].foldl guards start).toArray
      let goalsOld := goals.map fun (l, q) => (l, q o.model)
      let goalsNew := goals.map fun (l, q) => (l, q n.model)
      let defs := Pendula.Study.Def.all n.defs
      let mut reported := false
      for _ in [:count] do
        let (v, gen') := draw gen pool base
        gen := gen'
        let w := extend base n.extra n.defs v
        let mut wrong : List String := []
        let flows := [("entry", o.model.entry, n.model.entry), ("body", o.model.checkedBody, n.model.checkedBody),
          ("left", o.model.left, n.model.left), ("right", o.model.right, n.model.right)]
        for (label, a, b) in flows do
          let x := showExit o.sites v (a.run v)
          let y := showExit n.sites w (b.run w)
          if x != y then wrong := s!"{label}: old [{x}] new [{y}]" :: wrong
          if x.startsWith "fault" then t := {t with faults := t.faults + 1}
        for ((label, a), (_, b)) in goalsOld.zip goalsNew do
          let x := a.eval v
          let y := b.eval w
          if x != y then wrong := s!"{label}: old {x} new {y}" :: wrong
          if x && label != "domain" then t := {t with trueGoals := t.trueGoals + 1}
        if !defs.eval w then wrong := "definitions do not hold" :: wrong
        for i in [base:base + n.extra] do
          let x := w[i]!
          if defs.eval (w.set i (x + 1)) || (x > 0 && defs.eval (w.set i (x - 1))) then
            wrong := s!"slot {i} is not fixed by its definition" :: wrong
          -- A wrong value of a named slot must satisfy no goal: a counterexample stays real.
          let bad := w.set i (x + 1)
          if goalsNew.any (fun (_, q) => q.eval bad) then
            wrong := s!"a goal holds with a wrong value in slot {i}" :: wrong
        t := {t with inputs := t.inputs + 1, inDomain := t.inDomain + (if (goalsOld.head!.2).eval v then 1 else 0)}
        unless wrong.isEmpty do
          t := {t with differences := t.differences + 1}
          unless reported do
            IO.println s!"DIFFERENCE {dir} {o.decl.name.text} input {v}: {wrong.reverse}"
            reported := true
  IO.println s!"{mode}: functions {t.functions} (read in fewer steps: {t.changed}), named values {t.named}, inputs {t.inputs} (in the domain {t.inDomain}), fault exits {t.faults}, true goals {t.trueGoals}, refused by old {t.refusedOld} / new {t.refusedNew}, DIFFERENCES {t.differences}"
