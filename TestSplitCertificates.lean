import Pendula.Proof.Certificate

-- Issue #66: how a certificate writes the shape of a split, and the bound on its work.
open Pendula.Proof

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"TestSplitCertificates: {what}"

-- A chain of `n` nodes: more than the formulas here can follow.
private def comb : Nat → Split
  | 0 => .leaf
  | n+1 => .node (comb n) .leaf

private def nodes : Split → Nat
  | .leaf => 1
  | .node yes no => nodes yes + nodes no + 1

-- The shape of a split as a certificate writes it, and the count of the work it asks for.
private def testShape : IO Unit := do
  let s := Split.node (.node .leaf .leaf) .leaf
  check (String.ofList (s.code []) == "NNLLL") "the shape of a split"
  check ((Split.ofCode "NNLLL").map (·.code []) == some (s.code [])) "a shape read back"
  for broken in ["", "N", "NL", "NNLLLL", "NNXLL", String.ofList ((comb 5000).code [])] do
    check (Split.ofCode broken).isNone s!"a broken shape of {broken.length} characters is read"
  let test := fun (n : Nat) => Formula.test ⟨.var 0, .const n⟩
  let q := Formula.either (test 0) (.either (test 1) (test 2))
  let two := Split.node .leaf (.node .leaf .leaf)
  -- 5 nodes for the first split, then 3 for the second.
  check (splitWork two q 8 == some 0 && (splitWork two q 7).isNone) "count of the work"

def main : IO Unit := do
  testShape
  IO.println "split certificates: OK"
