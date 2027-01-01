import Pendula.Eval

set_option autoImplicit false

open Pendula.Front

private def radix : Nat := 1073741824

private def arg (high low : Int) : String :=
  "KernelNat::Nat60{low:" ++ toString low ++ ",high:" ++ toString high ++ "}"

private def packed (n : Nat) : Value :=
  .record "KernelNat::Nat60" [("low", .num (Int.ofNat (n % radix))),
    ("high", .num (Int.ofNat (n / radix)))]

private def check (u : UnitK) (entry : String) (xs : List String) (expected : Value) : IO Unit := do
  match u.run ("KernelNat::" ++ entry) xs with
  | .ok actual =>
    unless actual == expected do
      throw <| IO.userError s!"{entry} {xs}: {actual.render}; expected {expected.render}"
  | .error issue => throw <| IO.userError (toString issue)

def main : IO Unit := do
  let path := "examples-noyau/Naturals.pdl"
  let source ← match parseSource path (← IO.FS.readFile path) with
    | .ok source => pure source
    | .error issue => throw <| IO.userError (toString issue)
  let u ← match build [source] with
    | .ok u => pure u
    | .error issue => throw <| IO.userError (toString issue)
  let digits := [0, 1, radix / 2, radix - 2, radix - 1]
  let values := digits.flatMap fun h => digits.map fun lo => (h, lo)
  for (h, lo) in values do
    for (j, k) in values do
      let a := h * radix + lo
      let b := j * radix + k
      let xs := [arg (Int.ofNat h) (Int.ofNat lo), arg (Int.ofNat j) (Int.ofNat k)]
      let sum := a + b
      check u "add" xs (if sum < radix * radix then .success (packed sum) else .failure "Limit")
      check u "le" xs (.success (.truth (a ≤ b)))
  for invalid in [arg (-1) 0, arg 0 (-1), arg (Int.ofNat radix) 0, arg 0 (Int.ofNat radix)] do
    for op in ["add", "le"] do
      check u op [invalid, arg 0 0] (.failure "Invalid")
      check u op [arg 0 0, invalid] (.failure "Invalid")
  IO.println "Naturals: 625 pairs; addition, order and 16 invalid-input checks."
