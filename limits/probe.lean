import Pendula.Proof.Search
import Pendula.Snapshot
open Pendula.Proof Pendula.Front

def cap : Nat := 1000000000000000000
def sat (n : Nat) := min n cap

partial def leaves : Flow → Nat
  | .stop _ => 1
  | .branch _ y n => leaves y + leaves n
  | .restrict _ y => leaves y

partial def size : Formula → Nat
  | .lit _ | .test _ => 1
  | .neg a => 1 + size a
  | .both a b | .either a b => 1 + size a + size b

-- number of DNF branches and longest branch, the quantities `Formula.bounded` limits
partial def dnf (f : Formula) (want : Bool) : Nat × Nat :=
  match f with
  | .test _ => (1, 1)
  | .lit b => (if b == want then 1 else 0, 0)
  | .neg a => dnf a (!want)
  | .both a b | .either a b =>
    let (x, m) := dnf a want
    let (y, n) := dnf b want
    let conj := match f with | .both .. => want | _ => !want
    if conj then (sat (x * y), m + n) else (sat (x + y), max m n)

def key (r : Row) : String := s!"{r.lhs.bias}{r.lhs.coeff}<={r.rhs.bias}{r.rhs.coeff}"

partial def simp' (m : List (String × Bool)) : Formula → Formula
  | .lit b => .lit b
  | .test r => match m.lookup (key r) with | some b => .lit b | none => .test r
  | .neg a => match simp' m a with | .lit b => .lit (!b) | x => .neg x
  | .both a b => match simp' m a with
    | .lit false => .lit false
    | .lit true => simp' m b
    | x => match simp' m b with | .lit false => .lit false | .lit true => x | y => .both x y
  | .either a b => match simp' m a with
    | .lit true => .lit true
    | .lit false => simp' m b
    | x => match simp' m b with | .lit true => .lit true | .lit false => x | y => .either x y

partial def firstAtom : Formula → Option Row
  | .lit _ => none
  | .test r => some r
  | .neg a => firstAtom a
  | .both a b | .either a b => firstAtom a <|> firstAtom b

structure T where
  nodes : Nat := 0
  falseLeaves : Nat := 0
  weightLeaves : Nat := 0
  witness : Nat := 0
  stuck : Nat := 0

-- case split on one inequality at a time, stopping as soon as the path is impossible
partial def split (width : Nat) (path : List Row) (m : List (String × Bool)) (f : Formula) : StateM T Unit := do
  if (← get).nodes > 200000 then return
  modify fun t => {t with nodes := t.nodes + 1}
  let g := simp' m f
  if let .lit false := g then modify (fun t => {t with falseLeaves := t.falseLeaves + 1}); return
  let conj := path.foldl (fun a r => Formula.both a (.test r)) (.lit true)
  match (Search.search width conj).1 with
  | .closed _ => modify fun t => {t with weightLeaves := t.weightLeaves + 1}
  | e =>
    match firstAtom g with
    | none => modify fun t => {t with witness := t.witness + 1}
    | some r =>
      if let .unknown := e then if path.length > 200 then modify (fun t => {t with stuck := t.stuck + 1}); return
      split width (r :: path) ((key r, true) :: m) f
      split width (r.flip :: path) ((key r, false) :: m) f

def main (args : List String) : IO Unit := do
  let f ← Pendula.Snapshot.reopen args.head!
  let tasks ← IO.ofExcept (obligations f)
  let out ← IO.getStdout
  for o in tasks do
    let md := o.model
    out.putStrLn s!"FN {o.decl.name.text} slots={o.slots} leaves entry={leaves md.entry} body={leaves md.checkedBody} candidate={leaves md.left}"
    out.flush
    for (label, q) in [("domain", md.domain), ("violation", md.violation), ("defined", md.undefinedPost), ("unique", md.ambiguous)] do
      let (b, r) := dnf q true
      let (_, t) := (split o.slots [] [] q).run {}
      let note := if t.nodes > 200000 then " (stopped)" else ""
      out.putStrLn s!"  {label}: formula={size q} dnf={b} rows={r} | split nodes={t.nodes} leaves(false={t.falseLeaves} weights={t.weightLeaves} witness={t.witness}){note}"
      out.flush
