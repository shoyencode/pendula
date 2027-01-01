import Pendula.PilotCommand
import Pendula.Proof.Replay

set_option autoImplicit false

open Pendula.Front Pendula.Proof Pendula.Proof.Pilot Pendula.Snapshot

private def trial {α : Type} (work : Work α) : Except String α :=
  work.run' {}

private def invoke (unit : UnitK) (entry : String) (args : List Nat) : Work Value := do
  match ← evaluated unit entry (args.map toString) with
  | .success v => return v
  | .failure reason => throw ("NAT_DIGIT_" ++ reason)
  | _ => throw "NAT_DIGIT_RESULT"

private def scale (unit : UnitK) (n weight : Nat) : Work Nat := do
  let mut carry := 0
  let mut result := #[]
  for x in digits n do
    let .record "KernelNat::Nat60" [("low", .num lo), ("high", .num hi)] ←
      invoke unit "KernelScaling::scaleDigit" [x, weight, carry] | throw "NAT_DIGIT_SHAPE"
    unless 0 ≤ lo && lo.toNat < radix && 0 ≤ hi && hi.toNat ≤ 256 do throw "NAT_DIGIT_SHAPE"
    result := result.push lo.toNat
    carry := hi.toNat
  if carry != 0 then result := result.push carry
  return fromDigits result.toList

private def mul (unit : UnitK) (a b : Nat) : Work Nat := do
  if b == 0 then return 0
  let bits := bitsLE (b.log2 + 1) b
  computeNat unit "KernelSum::product" [vectorArg (digits a), vectorArg bits]

private def checkRows (unit : UnitK) (rows : Formula.Branches) (weights : Formula.Weights) :
    Work Nat := do
  unless admissibleWeights rows weights do throw "WEIGHTS_SHAPE"
  for (branch, ws) in rows.zip weights do
    let actual ← closeBranch unit branch ws
    unless actual == Formula.check [branch] [ws] do throw "LEAN_DISAGREEMENT"
    unless actual do throw "CLOSURE_REJECTED"
  return rows.length

private def check (unit : UnitK) (f : Formula) (weights : Formula.Weights) :
    Work Nat := do
  unless f.bounded do throw "BRANCH_LIMIT"
  checkRows unit (f.branches true) weights

private def limits (unit : UnitK) : IO Unit := do
  for (args, expected) in [
    (["8191", "1", "8192"], Value.success (.num 8192)),
    (["8191", "2", "8192"], .failure "Invalid"),
    (["2147483647", "2147483647", "8192"], .failure "Invalid")] do
    unless (← IO.ofExcept (unit.run "KernelBlocks::blockEnd" args)) == expected do
      throw <| IO.userError s!"BLOCK_RANGE: {args}"
  let n := radix - 1
  for (lhs, rhs, weights, strict, expected) in [
    ([n,1], [0,n], [256,0], true, true),
    ([10,8], [9,10], [1,2], true, false),
    ([10,8], [9,9], [1,1], false, true),
    ([2^150,1], [2^150,0], [1,1], true, true)] do
    unless (← IO.ofExcept (trial (compareColumn unit lhs rhs weights strict))) == expected do
      throw <| IO.userError "COLUMN_CONTROL"
  for args in [
    ["vec[1]", "vec[0]", "vec[1]", "0", "true"],
    ["vec[1]", "vec[0]", "vec[2,3]", "1", "true"],
    ["vec[1,1]", "vec[0,0]", "vec[256,1]", "1", "true"],
    ["vec[-1]", "vec[0]", "vec[1]", "1", "true"]] do
    unless (← IO.ofExcept (unit.run "KernelColumns::compare" args)) == .failure "Invalid" do
      throw <| IO.userError "COLUMN_INVALID"
  for n in [0, 1, radix - 1, radix, radix + 1, 2^60 - 1, 2^130 + 1] do
    for weight in [0, 1, 2, 255, 256] do
      unless (← IO.ofExcept (trial (scale unit n weight))) == n * weight do
        throw <| IO.userError s!"SCALE_CONTROL: {n} {weight}"
  match trial (invoke unit "KernelScaling::scaleDigit" [radix - 1, 256, 256]) with
  | .ok (.record "KernelNat::Nat60" [("low", .num 0), ("high", .num 256)]) => pure ()
  | _ => throw <| IO.userError "SCALE_CARRY_CONTROL"
  for args in [[radix,1,0], [1,257,0], [1,1,257]] do
    match trial (invoke unit "KernelScaling::scaleDigit" args) with
    | .error "NAT_DIGIT_Invalid" => pure ()
    | _ => throw <| IO.userError "SCALE_INVALID"
  let row : Row := ⟨Lin.const (radix * radix - 1), Lin.const 0⟩
  let cases : List (Except String Bool × Except String Bool) := [
    (trial (closeBranch unit [row] []), .error "WEIGHTS_SHAPE"),
    (trial (closeBranch unit [row] [257]), .error "WEIGHTS_SHAPE"),
    (trial (closeBranch unit [row] [2]), .ok true),
    (trial (closeBranch unit [row] [1]), .ok true),
    (trial (closeBranch unit [row] [0]), .ok false),
    ((closeBranch unit [row] [1]).run' {calls := 0}, .error "PRIMITIVE_CALLS")]
  for (actual, expected) in cases do
    let same := match actual, expected with
      | .ok a, .ok b => a == b
      | .error a, .error b => a == b
      | _, _ => false
    unless same do throw <| IO.userError s!"LIMIT_CONTROL: {repr actual}"

private def witnessControls (unit : UnitK) : IO Unit := do
  for (term, values) in [
    ((⟨1, [2,3]⟩ : Lin), [5,7]), (⟨radix, [0,2^100,1]⟩, [0,4294967295,1]),
    (⟨7, [3,9]⟩, [2]), (⟨7, [3]⟩, [2,9]), (⟨2^130, []⟩, [0])] do
    unless (← IO.ofExcept (trial (evalLin unit term values))) == term.eval values do
      throw <| IO.userError "DOT_CONTROL"
  for (code, expected) in [
    ([0,5,1], false), ([1,5,0], false), ([1,8198,0], true), ([0,8198,1], true),
    ([1,2], false), ([1,8198,1,2], false), ([0,5,1,2], true)] do
    unless (← IO.ofExcept (trial (runCircuit unit code (fun _ => throw "UNEXPECTED_ATOM")))) == expected do
      throw <| IO.userError s!"CIRCUIT_TEST: {code}"
  for code in [[], [2], [1,3], [1,7], [1,8196], [1,0], [1,2147483647]] do
    match trial (runCircuit unit code (fun _ => throw "UNEXPECTED_ATOM")) with
    | .error "CIRCUIT_SHAPE" => pure ()
    | _ => throw <| IO.userError s!"CIRCUIT_INVALID: {code}"
  let program := -1 :: List.replicate 33 (2 : Int) ++ [8198, -2]
  let needed := fun i => if i == 0 then pure false else throw "SKIPPED_ATOM"
  unless ← IO.ofExcept (trial (runCircuit unit program needed)) do
    throw <| IO.userError "CIRCUIT_RESUME_JUMP"
  let dense := (-1 : Int) :: (List.replicate 63 [5, -1]).flatten
  unless ← IO.ofExcept ((runCircuit unit dense (fun _ => pure true)).run' {steps := 36000}) do
    throw <| IO.userError "CIRCUIT_DENSE_BUDGET"
  let orders := [0, 1, radix - 1, radix, radix + 1, 2^60 - 1, 2^60, 2^100 + 5]
  for x in orders do
    for y in orders do
      unless (← IO.ofExcept (trial (le unit x y))) == (x ≤ y) do
        throw <| IO.userError s!"VECTOR_ORDER: {x} {y}"
  for (args, expected) in [
    (["vec[1]", "vec[1,0]"], Value.success (.truth true)),
    (["vec[1,0]", "vec[1]"], .success (.truth true)),
    (["vec[1073741823,0]", "vec[0,1]"], .success (.truth true)),
    (["vec[0,1]", "vec[1073741823,0]"], .success (.truth false)),
    (["vec[-1]", "vec[0,1]"], .failure "Invalid"),
    (["vec[1,0,1073741824]", "vec[0]"], .failure "Invalid"),
    (["vec[1]", "vec[0,1073741824]"], .failure "Invalid")] do
    unless (← IO.ofExcept (unit.run "KernelSum::lessOrEqual" args)) == expected do
      throw <| IO.userError s!"VECTOR_ORDER_INPUT: {args}"
  let large := radix * radix - 1
  let checkMul := fun a b expected =>
    match trial (mul unit a b) with
    | .ok n => unless n == expected do throw <| IO.userError "PRODUCT_MISMATCH"
    | .error reason => throw <| IO.userError reason
  checkMul (radix + 1) (radix - 1) large
  checkMul large 1 large
  checkMul large 0 0
  checkMul (2^100) (2^30 + 1) (2^130 + 2^100)
  checkMul 1 (2^130) (2^130)
  match trial (computeNat unit "KernelSum::product" ["vec[2]", "vec[1,2]"]) with
  | .error "NAT_DIGIT_Invalid" => pure ()
  | _ => throw <| IO.userError "PRODUCT_INVALID_BIT"
  let wide := Formula.test ⟨⟨0, [large]⟩, Lin.const 0⟩
  let bound := Formula.test ⟨Lin.var 0, Lin.const 4294967295⟩
  let expensive := Formula.test ⟨⟨0, List.replicate maxSlots large⟩, Lin.const 0⟩
  let full := List.replicate maxSlots 4294967295
  let cases : List (Except String Bool × Except String Bool) := [
    (trial (checkWitness unit wide 1 [2]), .ok false),
    (trial (checkWitness unit (.either (.lit true) wide) 1 [2]), .ok true),
    (trial (checkWitness unit (.neg bound) 1 [4294967295]), .ok false),
    (trial (checkWitness unit bound 1 [4294967295]), .ok true),
    (trial (checkWitness unit bound 1 [4294967296]), .error "WITNESS_SHAPE"),
    (trial (checkWitness unit bound 1 []), .error "WITNESS_SHAPE"),
    (trial (checkWitness unit expensive maxSlots full), .error "EVAL_LIMIT"),
    (trial (checkWitness unit (.either (.lit true) expensive) maxSlots full), .ok true),
    (trial (checkWitness unit (.both (.lit false) expensive) maxSlots full), .ok false),
    (trial (checkWitness unit (.either (.lit false) expensive) maxSlots full), .error "EVAL_LIMIT"),
    (trial (checkWitness unit (.neg (.both bound (.either (.lit true) expensive))) maxSlots full), .ok false)]
  for (actual, expected) in cases do
    let same := match actual, expected with
      | .ok a, .ok b => a == b
      | .error a, .error b => a == b
      | _, _ => false
    unless same do throw <| IO.userError s!"WITNESS_CONTROL: {repr actual}"

private def admitted (unit : UnitK) (states : List Int) : IO Bool :=
  IO.ofExcept (trial (decision unit "strict" (states.zipWith (· == ·) [1, 2, 2, 2])))

private def strictControls (unit : UnitK) : IO Unit := do
  for x in [false, true] do
    unless (← IO.ofExcept (trial (decision unit "negated" [x]))) == !x do
      throw <| IO.userError "NEGATION_CONTROL"
    for y in [false, true] do
      unless (← IO.ofExcept (trial (decision unit "right" [x, y]))) == (x == y) &&
          (← IO.ofExcept (trial (decision unit "branch" [x, y]))) == (x && y) do
        throw <| IO.userError "TRANSITION_CONTROL"
  let tokens : List Int := [0, 1, 2]
  let mut accepted := 0
  for domain in tokens do
    for execution in tokens do
      for defined in tokens do
        for unique in tokens do
          let states := [domain, execution, defined, unique]
          let got ← admitted unit states
          unless got == (states == [1, 2, 2, 2]) do
            throw <| IO.userError s!"STRICT_CONTROL: {states}"
          if got then accepted := accepted + 1
  unless accepted == 1 do throw <| IO.userError "STRICT_COUNT"

private def evidenceState : Evidence → Int
  | .unknown => 0
  | .witness _ => 1
  | .closed _ => 2
  | .split _ _ => 2

private def checked {α : Type} (action : Control α) : IO α := do
  match ← action.run with
  | .ok value => return value
  | .error failure => throw <| IO.userError (toString failure.issue)

private def compare (unit : UnitK) (args : List String) : IO Unit := do
  let [pkg, cert, sources] := args | throw <| IO.userError "USAGE: SNAPSHOT CERTIFICATE SOURCES"
  limits unit
  witnessControls unit
  strictControls unit
  let snapshot ← reopen pkg
  requireCurrent snapshot sources
  let certText ← readRegular cert
  let proof ← IO.ofExcept (Certificate.decode certText (some (formatFor snapshot)))
  let subject ← sha256 snapshot.unit.render
  unless proof.snapshot == snapshot.id && proof.subject == subject do
    throw <| IO.userError "SUBJECT_MISMATCH"
  let tasks ← IO.ofExcept (obligations snapshot)
  unless tasks.map (·.decl.name.text) == proof.records.map (·.name) do
    throw <| IO.userError "ROOT_INVENTORY"
  let mut closures := 0
  let mut branches := 0
  let mut witnesses := 0
  let mut unknown := 0
  let mut strict := 0
  let oracle ← Kernel.environment
  for (o, r) in tasks.zip proof.records do
    let jobs := [(o.model.domain, r.domain), (o.model.violation, r.violation),
      (o.model.undefinedPost, r.undefinedPost), (o.model.ambiguous, r.ambiguous)]
    let jobs ← match o.alternative r.violation, r.alternative with
      | some q, some e => pure (jobs ++ [(q, e)])
      | none, none => pure jobs
      | _, _ => throw <| IO.userError "ALTERNATIVE_SHAPE"
    for (q, e) in jobs do
      match e with
      | .closed weights =>
        match trial (check unit q weights) with
        | .ok n => closures := closures + 1; branches := branches + n
        | .error reason => throw <| IO.userError s!"{r.name}: {reason}"
      | .split tree weights =>
        let some rows := Split.paths [] q tree | throw <| IO.userError s!"{r.name}: SPLIT_SHAPE"
        match trial (checkRows unit rows weights) with
        | .ok n => closures := closures + 1; branches := branches + n
        | .error reason => throw <| IO.userError s!"{r.name}: {reason}"
      | .witness values =>
        match trial (checkWitness unit q o.slots values) with
        | .ok true =>
          unless q.eval values do throw <| IO.userError s!"{r.name}: LEAN_DISAGREEMENT"
          witnesses := witnesses + 1
        | .ok false => throw <| IO.userError s!"{r.name}: WITNESS_REJECTED"
        | .error reason => throw <| IO.userError s!"{r.name}: {reason}"
      | .unknown => unknown := unknown + 1
    let states := [r.domain, r.violation, r.undefinedPost, r.ambiguous].map evidenceState
    let decision ← admitted unit states
    let expected ← match ← (Kernel.replay oracle o r).run with
      | .ok result => pure result
      | .error failure => throw <| IO.userError (toString failure.issue)
    unless decision == expected do throw <| IO.userError s!"{r.name}: STRICT_DISAGREEMENT"
    if decision then strict := strict + 1
  let remaining ← IO.mkRef ({} : Budget)
  let experimental ← checked (verifyWith (pure (pilotCheck unit remaining)) pkg cert sources)
  let spent := maxPilotSteps - (← remaining.get).steps
  unless spent > 0 do throw <| IO.userError "PILOT_STEPS_NOT_DEBITED"
  let exact ← checked (verifyWith (preparePilot unit {steps := spent}) pkg cert sources)
  for (budget, detail) in [({steps := spent - 1}, "PILOT_STEPS"),
      ({calls := 0}, "PRIMITIVE_CALLS")] do
    let exhausted ← (verifyWith (preparePilot unit budget) pkg cert sources).run
    unless (match exhausted with
        | .error failure => failure.exitCode == 2 && failure.issue.tag == "K2_PILOT_LIMIT" &&
          failure.issue.detail == detail
        | .ok _ => false) do
      throw <| IO.userError s!"PILOT_BUDGET_CONTROL: {detail}"
  let reference ← checked (verify pkg cert sources)
  let json := Pendula.Diagnostics.reportJson {verbose := true} "verify"
  unless json experimental == json reference && json exact == json reference do
    throw <| IO.userError "REPORT_DISAGREEMENT"
  unless (← readRegular cert) == certText do throw <| IO.userError "CERT_CHANGED"
  requireUnchanged snapshot pkg sources
  IO.println s!"{subject}: {closures} exclusions, {branches} branches, {witnesses} witnesses, {unknown} open, {strict}/{tasks.length} strict; report {reference.verdict.label} matches, {spent} visits, OFFLINE_TEST_ONLY"

def main (args : List String) : IO UInt32 := do
  match args with
  | "--pilot" :: rest => Pendula.PilotCommand.run "verify" rest
  | "--pilot-diff" :: rest => Pendula.PilotCommand.run "diff" rest
  | "--pilot-mutations" :: rest => Pendula.PilotCommand.run "mutations" rest
  | _ => compare (← checked loadPilot) args *> pure 0
