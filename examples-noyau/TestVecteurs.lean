import Pendula.Eval
import Pendula.Proof.Reader

set_option autoImplicit false

open Pendula.Front Pendula.Snapshot

private def expect (test : Bool) (context : String) : IO Unit :=
  unless test do throw <| IO.userError context

private def rejected (value : Except Issue Value) (tag : String) : IO Unit := do
  match value with
  | .error issue => expect (issue.tag == tag) s!"{tag}: {issue}"
  | .ok actual => throw <| IO.userError s!"Expected {tag}, got {actual.render}"

private def vector (xs : List Nat) :=
  "vec[" ++ String.intercalate "," (xs.map toString) ++ "]"

def main : IO Unit := do
  let program := "module V;
    record Box { values: Vec[I32] }
    fn at(xs:Vec[I32], i:I32) -> I32 { vec_get[xs,i] }
    fn len(xs:Vec[I32]) -> I32 { vec_length[xs] }
    fn push(xs:Vec[I32]) -> Vec[I32] { vec_push[xs,7] }
    fn put(xs:Vec[I32], i:I32) -> Vec[I32] { vec_set[xs,i,7] }
    fn preserve(xs:Vec[I32]) -> I32 { bind other=vec_set[xs,0,7]; vec_get[xs,0] }
    fn immutable(xs:Vec[I32]) -> I32 { bind other=vec_push[xs,7]; vec_length[xs] }
    fn nested(v:Box) -> I32 { vec_length[v.values] }"
  let parsed ← IO.ofExcept (parseSource "V.pdl" program)
  let unit ← IO.ofExcept (build [parsed])
  expect ((← IO.ofExcept (unit.run "V::at" ["vec[4,-3,4]","1"])) == .num (-3)) "INDEX_ORDER"
  let lookup ← IO.ofExcept (unit.prepareRun "V::at" ["vec[4,-3,4]"])
  for (i, expected) in [("0", 4), ("1", -3)] do
    let (actual, _) ← IO.ofExcept (lookup [i] defaultEvalFuel)
    expect (actual == .num expected) s!"PREPARED_LOOKUP: {i}"
  rejected ((lookup [] defaultEvalFuel).map Prod.fst) "ARITY"
  rejected ((lookup ["0"] 0).map Prod.fst) "EVAL_LIMIT"
  expect ((← IO.ofExcept (unit.run "V::push" ["vec[4]"])) == .vector #[4,7]) "APPEND_ORDER"
  expect ((← IO.ofExcept (unit.run "V::put" ["vec[1,2]","0"])) == .vector #[7,2]) "SET_ORDER"
  expect ((← IO.ofExcept (unit.run "V::preserve" ["vec[1]"])) == .num 1) "SET_MUTATED"
  expect ((← IO.ofExcept (unit.run "V::immutable" ["vec[4]"])) == .num 1) "APPEND_MUTATED"
  expect ((← IO.ofExcept (unit.run "V::nested" ["V::Box{values:vec[-1,2]}"])) == .num 2) "NESTED_VECTOR"
  rejected (unit.run "V::at" ["vec[]","0"]) "VECTOR_INDEX"
  rejected (unit.run "V::at" ["vec[4]","-1"]) "VECTOR_INDEX"
  rejected (unit.run "V::put" ["vec[4]","1"]) "VECTOR_INDEX"
  rejected (unit.run "V::len" [vector (List.replicate (maxVectorItems + 1) 0)]) "VECTOR_LIMIT"
  let full := vector (List.replicate maxVectorItems 0)
  expect ((← IO.ofExcept (unit.run "V::len" [full])) == .num (Int.ofNat maxVectorItems)) "CAPACITY"
  rejected (unit.run "V::push" [full]) "VECTOR_LIMIT"
  for (body, tag) in [
    ("const C:I32 = vec_length[vec[1]];", "VECTOR_SCOPE"),
    ("fn f() -> I32 ensures x: vec_length[vec[]] = 0; { 0 }", "VECTOR_SCOPE"),
    ("fn f() -> Vec[I32] { vec[true] }", "TYPE"),
    ("fn f() -> I32 { vec_get[vec[],true] }", "TYPE"),
    ("fn f() -> Bool { vec[1] = vec[1] }", "VECTOR_SCOPE")] do
    let code ← IO.ofExcept (parseSource "Bad.pdl" ("module Bad;\n" ++ body))
    match build [code] with
    | .error issue => expect (issue.tag == tag) s!"{tag}: {issue}"
    | .ok _ => throw <| IO.userError s!"Unexpected acceptance: {body}"
  IO.FS.withTempDir fun tmp => do
    let src := tmp / "source"
    IO.FS.createDir src
    IO.FS.writeFile (src / "V.pdl") program
    let snapshot ← reopen (← capture src tmp)
    match Pendula.Proof.Reader.validate snapshot with
    | .error failure => expect (failure.contains "READER_VECTOR_UNSUPPORTED") failure
    | .ok _ => throw <| IO.userError "Historical proof profile accepted vectors"
  IO.println "Vec[I32]: order, bounds, immutable append and historical profile rejection"
