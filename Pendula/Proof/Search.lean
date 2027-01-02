import Pendula.Proof.Certificate
import Std.Data.HashMap

set_option autoImplicit false

namespace Pendula.Proof.Search

-- Untrusted search over offset + dot(coeff, inputs) <= 0. The weights
-- remember how each derived row follows from the original inequalities.
private inductive Origin where
  | given (i : Nat)
  | sum (a : Nat) (x : Origin) (b : Nat) (y : Origin)

-- A derived row shares the rows that it comes from, and this walks each share again. Every leaf
-- adds at least 1 to `copies`, so it stays small where it is called: up to `maxCopies`.
private def Origin.add (times : Nat) : Origin → Array Nat → Array Nat
  | .given i, w => w.modify i (· + times)
  | .sum a x b y, w => y.add (times * b) (x.add (times * a) w)

private structure Constraint where
  offset : Int
  coeff : List Int
  copies : Nat -- the sum of its weights
  origin : Origin

-- Above `maxCopies` the caller refuses the weights, so they are not written out.
private def Constraint.weights (count : Nat) (r : Constraint) : List Nat :=
  if r.copies > maxCopies then [r.copies] else (r.origin.add 1 (Array.replicate count 0)).toList

private def constraint (width i : Nat) (row : Row) : Constraint :=
  let coeff := (List.range width).map fun j =>
    Int.ofNat (row.lhs.coeff[j]?.getD 0) - Int.ofNat (row.rhs.coeff[j]?.getD 0)
  ⟨Int.ofNat row.lhs.bias - Int.ofNat row.rhs.bias, coeff, 1, .given i⟩

private def head (r : Constraint) := r.coeff.headD 0

private def eliminate (upper lower : Constraint) : Constraint :=
  let g := Nat.gcd (head upper).natAbs (head lower).natAbs
  let a := (head lower).natAbs / g
  let b := (head upper).natAbs / g
  let combine := fun (x y : Int) => Int.ofNat a * x + Int.ofNat b * y
  ⟨combine upper.offset lower.offset,
    List.zipWith combine upper.coeff.tail lower.coeff.tail,
    a * upper.copies + b * lower.copies, .sum a upper.origin b lower.origin⟩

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

-- The result, and `spent` plus, for each row that the elimination sorts, the number of rows then
-- kept: what comparing it with all of them would cost. It can reach hundreds of millions for one
-- function (issue 167). `count` is the number of rows that the weights are about.
private def solveBranch (count : Nat) (rows : List Constraint) (width spent : Nat) :
    Result × Nat := Id.run do
  let mut spent := spent
  -- The rows kept, oldest first, and where the row with these coefficients is.
  let mut kept : Array (Option Constraint) := #[]
  let mut place : Std.HashMap (List Int) Nat := {}
  for r in rows do
    if r.offset > 0 && r.coeff.all (· ≥ 0) then return (.clash (r.weights count), spent)
    if r.offset ≤ 0 && r.coeff.all (· ≤ 0) then continue
    if r.copies > maxCopies then return (.limit, spent)
    spent := spent + place.size + 1
    if let some i := place[r.coeff]? then
      if let some (some a) := kept[i]? then
        if a.offset ≥ r.offset then continue
      kept := kept.set! i none
    place := place.insert r.coeff kept.size
    kept := kept.push (some r)
  let active := kept.foldl (fun rest r => match r with | some r => r :: rest | none => rest) []
  match width with
  | 0 => return (.solution [], spent)
  | n+1 =>
    let upper := active.filter (fun r => head r > 0)
    let lower := active.filter (fun r => head r < 0)
    if upper.length * lower.length > maxBoundPairs then return (.limit, spent)
    -- Dropping a positive coefficient also uses the implicit bound x >= 0.
    let mut projected := (active.filter (fun r => head r ≥ 0)).map fun r =>
      {r with coeff := r.coeff.tail}
    for u in upper do
      for l in lower do projected := eliminate u l :: projected
    match solveBranch count projected n spent with
    | (.solution tail, total) =>
      let some x := choose active tail | return (.stuck, total)
      return (.solution (x :: tail), total)
    | other => return other

-- The checkers' own limits on splits are wider: these two only bound the search, over all the
-- goals of a function, so that it does not spend long on a split that the official checker
-- would then refuse. They do not say what that checker accepts: its kernel limit does, and
-- the producer of a certificate asks it (`Comparison.lean`). `terms` are the inequalities of
-- the paths and their coefficients, each counted again for each copy that a weight asks for;
-- `work` is the formula nodes that a split walks.
def maxSearchTerms := 75000
def maxSearchWork := 3000000
-- What one search of one goal may spend in eliminations, with or without a split, as
-- `solveBranch` counts it. The most that a realistic program needs for its answer is about
-- 3,000,000 (the seat table of issue 59); contrived ones need up to 615,000,000, for proofs and
-- counterexamples that are kept.
def maxSearchElimination := 700000000

/-- What the splits of one function may still use. -/
structure Room where
  nodes : Nat := maxTreeNodes
  work : Nat := maxSearchWork
  terms : Nat := maxSearchTerms
  /-- For each search of a goal by itself: no answer takes from it. -/
  elimination : Nat := maxSearchElimination
  /-- Whether a split that closes a goal is the answer. A counterexample always is. -/
  keep : Bool := true

private def pathCost (path : List Row) (weights : List Nat) : Nat :=
  (path.zip weights).foldl (init := 0) fun total (row, copies) =>
    total + (1 + copies) * (1 + row.lhs.coeff.length + row.rhs.coeff.length)

-- The state of one split search: what it may still spend, the weights of the paths closed so
-- far, and why some path is not closed.
private structure Walk where
  room : Room
  weights : Array (List Nat) := #[]
  witness : Option Assignment := none
  stopped : Bool := false
  spent : Nat := 0
  pending : Bool := false
  limited : Bool := false

-- One path of the split that `Split.paths` will list: close it by weights, refute the goal
-- with one of its solutions, or split on the first inequality left. `depth` is never below
-- the nodes left.
private def walk (width : Nat) (goal : Formula) :
    (depth : Nat) → List Row → Formula → Walk → Split × Walk
  | 0, _, _, w => (.leaf, {w with stopped := true})
  | depth + 1, path, f, w => Id.run do
    if w.stopped || w.witness.isSome then return (.leaf, w)
    if w.room.nodes == 0 || w.spent ≥ w.room.elimination then return (.leaf, {w with stopped := true})
    let w := {w with room.nodes := w.room.nodes - 1}
    if Split.lit? f == some false then return (.leaf, w)
    let (solved, spent) :=
      solveBranch path.length (path.mapIdx (constraint width)) width w.spent
    let w := {w with spent}
    let mut limit := false
    match solved with
    | .clash ns =>
      if ns.sum > maxCopies then return (.leaf, {w with limited := true})
      if !Formula.check [path] [ns] then return (.leaf, {w with pending := true})
      let cost := pathCost path ns
      if cost > w.room.terms then return (.leaf, {w with stopped := true})
      return (.leaf, {w with weights := w.weights.push ns, room.terms := w.room.terms - cost})
    | .solution v =>
      if goal.eval v then return (.leaf, {w with witness := some v})
    | .stuck => pure ()
    | .limit => limit := true
    let some r := Split.first f
      | return (.leaf, if limit then {w with limited := true} else {w with pending := true})
    let some work := chargeNodes (formulaSize f) w.room.work
      | return (.leaf, {w with stopped := true})
    let (yes, w) := walk width goal depth (r :: path) (Split.subst r true f) {w with room.work := work}
    let (no, w) := walk width goal depth (r.flip :: path) (Split.subst r false f) w
    return (.node yes no, w)

-- For a goal over the limits of `closed`.
private def splitSearch (width : Nat) (goal : Formula) (room : Room) : Evidence × Option String :=
  let (tree, w) := walk width goal room.nodes [] goal {room}
  match w.witness with
  | some v => (.witness v, none)
  | none =>
    if w.stopped then (.unknown, some "BRANCH_LIMIT")
    else if w.limited then (.unknown, some "ELIMINATION_LIMIT")
    else if w.pending then (.unknown, some "NO_DERIVATION")
    else if !room.keep then (.unknown, some "BRANCH_LIMIT")
    else (.split tree w.weights.toList, none)

-- What the answer to `goal` leaves of `room` to the next goals of the function.
def Room.after (room : Room) (goal : Formula) : Evidence → Room
  | .split tree weights =>
    { room with
      nodes := (tree.charge room.nodes).getD 0
      work := (splitWork tree goal room.work).getD 0
      terms := room.terms -
        (((Split.paths [] goal tree).getD []).zip weights).foldl (init := 0)
          (fun total (path, ns) => total + pathCost path ns) }
  | .closed _ => room
  | .witness _ => room
  | .unknown => room

def search (width : Nat) (goal : Formula) (room : Room := {}) :
    Evidence × Option String := Id.run do
  if width > maxSlots then return (.unknown, some "INPUT_LIMIT")
  if !goal.bounded then return splitSearch width goal room
  let mut spent := 0
  let mut pending := false
  let mut limited := false
  let mut weights := #[]
  for rows in goal.branches true do
    if spent ≥ room.elimination then
      limited := true
      break
    let constraints := rows.mapIdx (constraint width)
    let (solved, total) := solveBranch rows.length constraints width spent
    spent := total
    match solved with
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
def searchBuilt (built : Bool) (width : Nat) (goal : Formula) (room : Room := {}) :
    Evidence × Option String :=
  if built then search width goal room else (.unknown, some "BRANCH_LIMIT")

/-- The splits of earlier goals leave a later one less than the `start` of the function. A goal
that a limit leaves open then is still searched for a counterexample with all of `start`, which
charges nothing: a split never costs a counterexample. -/
def withCounterexample (start room : Room) (decide : Room → Evidence × Option String) :
    Evidence × Option String :=
  let found := decide room
  -- Every split takes nodes, so with as many as at the start, nothing was taken.
  if found.2 != some "BRANCH_LIMIT" || room.nodes == start.nodes then found else
  match decide {start with keep := false} with
  | (.witness v, why) => (.witness v, why)
  | _ => found

-- Search limits explain an open goal in a live comparison. They are not
-- evidence and must not be taken from a producer's certificate.
def recordWithReasons (o : Obligation) (start : Room := {}) : Record × List (String × String) :=
  -- The splits of all the goals of a function share one budget, in the order of `Record.answers`.
  let decideGoal := fun goal room =>
    withCounterexample start room (searchBuilt (!o.notBuilt) o.slots goal ·)
  let (domain, d) := decideGoal o.model.domain start
  let room := start.after o.model.domain domain
  let (violation, v) := decideGoal o.model.violation room
  let room := room.after o.model.violation violation
  let (undefinedPost, p) := decideGoal o.model.undefinedPost room
  let room := room.after o.model.undefinedPost undefinedPost
  let (ambiguous, u) := decideGoal o.model.ambiguous room
  let room := room.after o.model.ambiguous ambiguous
  let alternative := (o.alternative violation).map (decideGoal · room)
  let reasons := [("domain", d), ("execution", v), ("defined", p), ("unique", u),
    ("alternative", alternative.bind Prod.snd)]
  let record : Record := {
    name := o.decl.name.text, domain, violation, undefinedPost, ambiguous
    alternative := alternative.map Prod.fst }
  (record, reasons.filterMap fun (key, why) => why.map (key, ·))

def record (o : Obligation) : Record := (recordWithReasons o).1

/-- The goals are searched as usual, but no split is the answer: a goal that only a split
closes stays open. -/
def noSplits : Room := {keep := false}

/-- A room without a node: a goal over the limits of `closed` is not looked at. -/
def noSearch : Room := {nodes := 0}

def generate (f : Snapshot.Frozen) : IO Certificate := do
  let tasks ← IO.ofExcept (obligations f)
  let records := tasks.map record
  return ⟨certificateFormat (formatFor f) records, f.id, ← Snapshot.sha256 f.unit.render, records⟩

end Pendula.Proof.Search
