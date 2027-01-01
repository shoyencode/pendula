private def sideBySide (cases : Array (IO Unit)) : IO Unit := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      let some run := cases[← next.modifyGet fun i => (i, i + 1)]? | break
      run
  let other ← IO.asTask worker Task.Priority.dedicated
  let here ← worker.toBaseIO
  IO.ofExcept other.get
  IO.ofExcept here


/-- n cases, those in `bad` fail: how many ran, and did the whole fail? -/
def trial (n : Nat) (bad : List Nat) : IO (Nat × Nat × Bool) := do
  let ran ← IO.mkRef (#[] : Array Nat)
  let cases := (Array.range n).map fun i => do
    IO.sleep (UInt32.ofNat (1 + i * 7 % 5)); ran.modify (·.push i); if bad.contains i then throw <| IO.userError s!"{i}"
  let r ← (sideBySide cases).toBaseIO
  let xs ← ran.get
  return (xs.size, xs.toList.eraseDups.length, r matches .error _)
def main : IO UInt32 := do
  let mut wrong := 0; let mut total := 0
  for n in [0:18] do
    let (a, b, f) ← trial n []
    total := total + 1; if a != n || b != n || f then wrong := wrong + 1
    for i in [0:n] do
      let (a, b, f) ← trial n [i]
      total := total + 1; if !f || a != b || (n > 1 && a != n) then wrong := wrong + 1; IO.println s!"{n} [{i}] ran {a} {b} failed={f}"
      for j in [i+1:n] do
        let (_, _, f) ← trial n [i, j]
        total := total + 1; if !f then wrong := wrong + 1
  IO.println s!"{total} trials, {wrong} wrong"
  return 0
