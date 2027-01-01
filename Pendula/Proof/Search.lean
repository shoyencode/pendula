import Pendula.Proof.Certificate

set_option autoImplicit false

namespace Pendula.Proof.Search

-- Untrusted search over offset + dot(coeff, inputs) <= 0. The weights
-- remember how each derived row follows from the original inequalities.
private structure Constraint where
  offset : Int
  coeff : List Int
  weights : List Nat

private def constraint (width count i : Nat) (row : Row) : Constraint :=
  let coeff := (List.range width).map fun j =>
    Int.ofNat (row.lhs.coeff[j]?.getD 0) - Int.ofNat (row.rhs.coeff[j]?.getD 0)
  ⟨Int.ofNat row.lhs.bias - Int.ofNat row.rhs.bias, coeff, (List.replicate count 0).set i 1⟩

private def head (r : Constraint) := r.coeff.headD 0

private def eliminate (upper lower : Constraint) : Constraint :=
  let g := Nat.gcd (head upper).natAbs (head lower).natAbs
  let a := (head lower).natAbs / g
  let b := (head upper).natAbs / g
  let combine := fun (x y : Int) => Int.ofNat a * x + Int.ofNat b * y
  ⟨combine upper.offset lower.offset,
    List.zipWith combine upper.coeff.tail lower.coeff.tail,
    List.zipWith (fun x y => a * x + b * y) upper.weights lower.weights⟩

private def choose (rows : List Constraint) (tail : Assignment) : Option Nat := do
  let mut lo : Int := 0
  let mut hi : Int := 4294967295
  for r in rows do
    let rest := (List.zipWith (fun a x => a * Int.ofNat x) r.coeff.tail tail).foldl (· + ·) r.offset
    let k := head r
    if k > 0 then hi := min hi ((-rest) / k)
    else if k < 0 then lo := max lo (-((-rest) / (-k)))
    else guard (rest ≤ 0)
  guard (lo ≤ hi)
  -- Prefer an I32 close to zero when the interval permits it.
  return (max lo (min hi 2147483648)).toNat

private inductive Result where
  | clash (weights : List Nat)
  | solution (values : Assignment)
  | stuck
  | limit

private def solveBranch (rows : List Constraint) (width : Nat) : Result := Id.run do
  let mut active : List Constraint := []
  for r in rows do
    if r.offset > 0 && r.coeff.all (· ≥ 0) then return .clash r.weights
    if r.offset ≤ 0 && r.coeff.all (· ≤ 0) then continue
    if r.weights.sum > maxCopies then return .limit
    if active.any (fun a => a.coeff == r.coeff && a.offset ≥ r.offset) then continue
    active := r :: active.filter (·.coeff != r.coeff)
  match width with
  | 0 => return .solution []
  | n+1 =>
    let upper := active.filter (fun r => head r > 0)
    let lower := active.filter (fun r => head r < 0)
    if upper.length * lower.length > maxBoundPairs then return .limit
    -- Dropping a positive coefficient also uses the implicit bound x >= 0.
    let mut projected := (active.filter (fun r => head r ≥ 0)).map fun r =>
      {r with coeff := r.coeff.tail}
    for u in upper do
      for l in lower do projected := eliminate u l :: projected
    match solveBranch projected n with
    | .solution tail =>
      let some x := choose active tail | return .stuck
      return .solution (x :: tail)
    | other => return other

def search (width : Nat) (goal : Formula) : Evidence × Option String := Id.run do
  if width > maxSlots then return (.unknown, some "INPUT_LIMIT")
  if !goal.bounded then return (.unknown, some "BRANCH_LIMIT")
  let mut pending := false
  let mut limited := false
  let mut weights := #[]
  for rows in goal.branches true do
    let constraints := rows.mapIdx (constraint width rows.length)
    match solveBranch constraints width with
    | .solution v =>
      if goal.eval v then return (.witness v, none)
      pending := true
    | .clash ns =>
      if ns.sum > maxCopies then limited := true
      else if !Formula.check [rows] [ns] then pending := true
      else weights := weights.push ns
    | .stuck => pending := true
    | .limit => limited := true
  if limited then return (.unknown, some "ELIMINATION_LIMIT")
  if pending then return (.unknown, some "NO_DERIVATION")
  return (.closed weights.toList, none)

def solve (width : Nat) (goal : Formula) : Evidence := (search width goal).1

-- A goal that stands for a formula over the budget is not looked at.
def searchBuilt (built : Bool) (width : Nat) (goal : Formula) : Evidence × Option String :=
  if built then search width goal else (.unknown, some "BRANCH_LIMIT")

-- Search limits explain an open goal in a live comparison. They are not
-- evidence and must not be taken from a producer's certificate.
def recordWithReasons (o : Obligation) : Record × List (String × String) :=
  let decideGoal := searchBuilt (!o.notBuilt) o.slots
  let (domain, d) := decideGoal o.model.domain
  let (violation, v) := decideGoal o.model.violation
  let (undefinedPost, p) := decideGoal o.model.undefinedPost
  let (ambiguous, u) := decideGoal o.model.ambiguous
  let alternative := (o.alternative violation).map decideGoal
  let reasons := [("domain", d), ("execution", v), ("defined", p), ("unique", u),
    ("alternative", alternative.bind Prod.snd)]
  let record : Record := {
    name := o.decl.name.text, domain, violation, undefinedPost, ambiguous
    alternative := alternative.map Prod.fst }
  (record, reasons.filterMap fun (key, why) => why.map (key, ·))

def record (o : Obligation) : Record := (recordWithReasons o).1

def generate (f : Snapshot.Frozen) : IO Certificate := do
  let tasks ← IO.ofExcept (obligations f)
  return ⟨formatFor f, f.id, ← Snapshot.sha256 f.unit.render, tasks.map record⟩

end Pendula.Proof.Search
