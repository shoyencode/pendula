import Pendula.Eval
set_option autoImplicit false
open Pendula.Front
abbrev R := StateRefT StdGen IO
def rnd (lo hi : Nat) : R Nat := modifyGet fun g => randNat g lo hi
def pick {α : Type} [Inhabited α] (xs : List α) : R α := do return xs[(← rnd 0 (xs.length-1))]!
inductive T | i | b deriving BEq, Inhabited
def consts := ["0","1","-1","2","7","2147483647","-2147483648","100","2147483646"]
-- vars : (name,type); fns : (name, param types, out type)
partial def ex (vars : List (String × T)) (fns : List (String × List T × T)) (t : T) (d : Nat) : R String := do
  let leaf : R String := do
    let vs := vars.filter (·.2 == t)
    if vs.isEmpty || (← rnd 0 3) == 0 then
      match t with | .i => pick consts | .b => pick ["true","false"]
    else return (← pick vs).1
  if d == 0 then return ← leaf
  let g := fun t => ex vars fns t (d-1)
  let calls := fns.filter (·.2.2 == t)
  if !calls.isEmpty && (← rnd 0 5) == 0 then
    let (n, ps, _) ← pick calls
    return s!"{n}({String.intercalate ", " (← ps.mapM g)})"
  match t, ← rnd 0 6 with
  | .i, 0 | .i, 1 => return s!"({← g .i} + {← g .i})"
  | .i, 2 => return s!"({← g .i} - {← g .i})"
  | .i, 3 | .i, 4 => return s!"(if {← g .b} then {← g .i} else {← g .i})"
  | .b, 0 | .b, 1 => return s!"({← g .i} {← pick ["<","<=",">",">=","=","!="]} {← g .i})"
  | .b, 2 => return s!"({← g .b} {← pick ["and","or","implies","="]} {← g .b})"
  | .b, 3 => return s!"(not {← g .b})"
  | .b, 4 => return s!"(as_int({← g .i}) + as_int({← g .i}) {← pick ["<=","=","<"]} as_int({← g .i}))"
  | _, _ => leaf
def tn : T → String | .i => "I32" | .b => "Bool"
def program : R String := do
  let mut out := "module M;\n"
  let mut fns := []
  for k in [0:← rnd 1 3] do
    let np ← rnd 1 3
    let ps ← (List.range np).mapM fun j => do return (s!"x{j}", (← pick [T.i, T.i, T.b]))
    let o ← pick [T.i, T.i, T.b]
    let body ← ex ps fns o (← rnd 0 3)
    let pre ← if (← rnd 0 1) == 0 then pure "" else do pure s!"  requires p: {← ex ps [] .b (← rnd 1 2)};\n"
    let isRes := (← rnd 0 4) == 0
    let guard ← ex ps [] .b 1
    let bodyR := if isRes then s!"if {guard} then error(E) else ok({body})" else body
    let post ← match ← rnd 0 3 with
      | 0 | 1 => pure s!"  ensures e: result = ({bodyR});\n"
      | 2 => if isRes then pure "  ensures e: result != error(E);\n" else do
          pure s!"  ensures e: {← ex (("result", o) :: ps) [] .b 2};\n"
      | _ => if isRes then pure s!"  ensures e: {guard} implies result = error(E);\n" else do
          pure s!"  ensures e: result = ({bodyR});\n  ensures f: {← ex (("result", o) :: ps) [] .b 1};\n"
    let ot := if isRes then s!"Result<{tn o}, E>" else tn o
    out := out ++ s!"fn f{k}({String.intercalate ", " (ps.map fun (n,t) => s!"{n}: {tn t}")}) -> {ot}\n{pre}{post}\{ {bodyR} }\n"
    unless isRes do fns := (s!"f{k}", ps.map (·.2), o) :: fns
  return out
def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!
  let dir := args[1]!
  let act : R Unit := do
    let mut i := 0
    let mut tries := 0
    while i < n && tries < 100000 do
      tries := tries + 1
      let src ← program
      let good := match parseSource "M.pdl" src >>= fun s => build [s] with | .ok _ => true | .error _ => false
      if good || tries % 40 == 0 then
        IO.FS.createDirAll s!"{dir}/p{i}/src"
        IO.FS.writeFile s!"{dir}/p{i}/src/M.pdl" src
        i := i + 1
  let _ ← act.run (mkStdGen 20261231)
