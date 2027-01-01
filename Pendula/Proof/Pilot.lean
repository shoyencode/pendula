import Pendula.PilotProgram
import Pendula.Diagnostics

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front Pendula.Snapshot

def radix : Nat := 1073741824

def digits (n : Nat) : List Nat :=
  if _h : n = 0 then [] else n % radix :: digits (n / radix)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

def fromDigits (xs : List Nat) : Nat :=
  xs.foldr (fun digit rest => digit + radix * rest) 0

private theorem digitsSpec (n : Nat) :
    fromDigits (digits n) = n ∧ ∀ d ∈ digits n, d < radix := by
  rw [digits]
  split
  · rename_i zero
    simp [fromDigits, zero]
  · have tail := digitsSpec (n / radix)
    constructor
    · change n % radix + radix * fromDigits (digits (n / radix)) = n
      rw [tail.1]
      exact Nat.mod_add_div n radix
    · intro d member
      rcases List.mem_cons.mp member with head | rest
      · rw [head]
        exact Nat.mod_lt _ (by decide)
      · exact tail.2 d rest
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

def bitsLE (width n : Nat) : List Nat :=
  (List.range width).map fun i => if n.testBit i then 1 else 0

private def bitsValue (bits : List Nat) : Nat :=
  bits.foldr (fun bit rest => bit + 2 * rest) 0

private theorem bitsLEExact (width n : Nat) (fits : n < 2 ^ width) :
    bitsValue (bitsLE width n) = n := by
  induction width generalizing n with
  | zero =>
    have eq : n = 0 := by simp at fits; omega
    simp [bitsLE, bitsValue, eq]
  | succ w ih =>
    have halfFits : n / 2 < 2 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using fits)
    have low : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      by_cases h : n % 2 = 1
      · simp [h]
      · have zero : n % 2 = 0 := by omega
        simp [zero]
    have splitBits :
        bitsLE (w + 1) n = (if n.testBit 0 then 1 else 0) :: bitsLE w (n / 2) := by
      simp [bitsLE, List.range_succ_eq_map, Nat.testBit_succ, Function.comp_apply]
    rw [splitBits]
    change (if n.testBit 0 then 1 else 0) + 2 * bitsValue (bitsLE w (n / 2)) = n
    rw [low, ih _ halfFits]
    exact Nat.mod_add_div n 2

private theorem witnessBitsExact (width : Nat) (values : Assignment)
    (accepted : witnessShape width values = true) :
    ∀ n ∈ values, bitsValue (bitsLE 32 n) = n := by
  simp [witnessShape, List.all_eq_true] at accepted
  intro n member
  exact bitsLEExact 32 n (Nat.lt_of_le_of_lt (accepted.2 n member) (by decide))

private theorem productBitsExact (n : Nat) :
    bitsValue (bitsLE (n.log2 + 1) n) = n :=
  bitsLEExact _ n Nat.lt_log2_self

private def paddedDigits (width : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (width - xs.length) 0

private def digitWidth (xs : List (List Nat)) : Nat :=
  xs.foldl (fun bound ds => max bound ds.length) 1

private theorem digitWidthBound (xs : List (List Nat)) (start : Nat) :
    let width := xs.foldl (fun bound ds => max bound ds.length) start
    start ≤ width ∧ ∀ ds ∈ xs, ds.length ≤ width := by
  induction xs generalizing start with
  | nil => simp
  | cons ds rest ih =>
    let bound := ih (max start ds.length)
    constructor
    · exact Nat.le_trans (Nat.le_max_left _ _) bound.1
    · intro row member
      rcases List.mem_cons.mp member with eq | tail
      · subst row
        exact Nat.le_trans (Nat.le_max_right _ _) bound.1
      · exact bound.2 row tail

private theorem fromZeroDigits (n : Nat) : fromDigits (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, fromDigits, List.foldr_cons] at ih ⊢
    simp [ih]

private theorem paddedDigitsValue (width n : Nat) :
    fromDigits (paddedDigits width (digits n)) = n := by
  have zero := fromZeroDigits (width - (digits n).length)
  have exactValue := (digitsSpec n).1
  unfold fromDigits at zero
  simpa only [paddedDigits, fromDigits, List.foldr_append, zero] using exactValue

private theorem packedBlock {α : Type} (pack : α → List Nat) (width i : Nat)
    (xs : List α) (item : α) (found : xs[i]? = some item)
    (shape : ∀ x ∈ xs, (pack x).length = width) :
    ((xs.flatMap pack).drop (i * width)).take width = pack item := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at found
    | cons x rest =>
      simp at found
      subst x
      simpa only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, ← shape item (by simp)]
        using (List.take_append_length (l₁ := pack item) (l₂ := rest.flatMap pack))
  | succ i ih =>
    cases xs with
    | nil => simp at found
    | cons x rest =>
      have blockLength := shape x (by simp)
      have tailShape : ∀ y ∈ rest, (pack y).length = width :=
        fun y member => shape y (List.mem_cons_of_mem _ member)
      simp only [List.getElem?_cons_succ] at found
      simp only [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (i * width) width]
      rw [← List.drop_drop, ← blockLength, List.drop_append_length, blockLength]
      exact ih rest found tailShape

private theorem digitBlockValue (xs : List Nat) (width i n : Nat) (found : xs[i]? = some n)
    (fits : ∀ ds ∈ xs.map digits, ds.length ≤ width) :
    fromDigits ((((xs.map digits).flatMap (paddedDigits width)).drop (i * width)).take width) =
      n := by
  have mapped : (xs.map digits)[i]? = some (digits n) := by simp [found]
  have block := packedBlock (paddedDigits width) width i (xs.map digits) (digits n) mapped
    (fun ds member => by
      simp only [paddedDigits, List.length_append, List.length_replicate]
      exact Nat.add_sub_of_le (fits ds member))
  rw [block, paddedDigitsValue]

private theorem valuationBlock (pairs : List (Nat × Nat)) (i : Nat) (pair : Nat × Nat)
    (found : pairs[i]? = some pair) :
    ((pairs.flatMap fun p => bitsLE 32 p.2).drop (i * 32)).take 32 = bitsLE 32 pair.2 := by
  apply packedBlock _ _ _ _ _ found
  intro item _
  simp [bitsLE]

private theorem valuationBlockValue (pairs : List (Nat × Nat)) (i : Nat) (pair : Nat × Nat)
    (found : pairs[i]? = some pair) (fits : pair.2 < 2 ^ 32) :
    bitsValue (((pairs.flatMap fun p => bitsLE 32 p.2).drop (i * 32)).take 32) = pair.2 := by
  rw [valuationBlock pairs i pair found, bitsLEExact 32 pair.2 fits]

private theorem blockOffsets (width count i j : Nat) (row : i < count) (digit : j < width) :
    i * width + width = (i + 1) * width ∧
    i * width + j < (i + 1) * width ∧ (i + 1) * width ≤ count * width := by
  refine ⟨(Nat.succ_mul i width).symm, ?_, Nat.mul_le_mul_right width (Nat.succ_le_of_lt row)⟩
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left digit _

/- What one function, or one comparison, may take; over it, only that function is not checked.
A function such as a two-argument maximum takes 155,420 visits, so this covers about 1,280 of
them. The official checker stops between 210 and 220 (`KERNEL_STEPS`). -/
def maxPilotSteps : Nat := 200000000

/- Each call also has its own limit. K/2 has its own, above `defaultEvalFuel` of `pendula run`:
the widest branch (96 rows) takes more than 100,000 visits, and so do some large numbers. -/
def maxPilotCallSteps : Nat := 500000
private def maxPilotWorkItems : Nat := 1000000
private def maxPilotFormulaDepth : Nat := 4096

structure Budget where
  calls : Nat := maxPilotWorkItems
  steps : Nat := maxPilotSteps

/-- The budget of a whole run: running out of it ends the run, as `maxRunAllocations` does for
the official checker. It holds five functions that use all of theirs. -/
def pilotRunBudget : Budget := {calls := 5 * maxPilotWorkItems, steps := 5 * maxPilotSteps}

abbrev Work := StateT Budget (Except String)

private def charge : Work Unit := do
  let left ← get
  if left.calls == 0 then throw "PRIMITIVE_CALLS"
  set {left with calls := left.calls - 1}

private def evaluatedWith (run : Nat → Except Issue (Value × Nat)) : Work Value := do
  charge
  let left ← get
  let fuel := min left.steps maxPilotCallSteps
  if fuel == 0 then throw "PILOT_STEPS"
  match run fuel with
  | .ok (value, remaining) =>
    set {left with steps := left.steps - (fuel - remaining)}
    return value
  | .error issue =>
    if issue.tag == "EVAL_LIMIT" && left.steps < maxPilotCallSteps then throw "PILOT_STEPS"
    throw issue.tag

def evaluated (unit : UnitK) (entry : String) (args : List String) : Work Value :=
  evaluatedWith (unit.runWithFuel entry args)

/-!
The pilot gives `Value`s to its program, never text: no step of a check goes
through the lexer or the parser of the arguments. `checkArgument` keeps the
refusals that reading the same value from text would give, with the same tags.
`evaluated` above remains for the tests, which call the modules with text.
-/

def checkArgument (ty : Ty) (value : Value) : Except Issue Value :=
  match ty, value with
  | .i32, .num n => if fitsI32 n then .ok value else .error {tag := "ARGUMENT"}
  | .bool, .truth _ => .ok value
  | .vector, .vector items =>
    if !(items.toList.take maxVectorItems).all fitsI32 then .error {tag := "SYNTAX"}
    else if items.size > maxVectorItems then .error {tag := "VECTOR_LIMIT"}
    else .ok value
  | _, _ => .error {tag := "ARGUMENT"}

def checkArguments (params : List (Token × Ty)) (args : List Value) :
    Except Issue (List Value) := do
  unless args.length == params.length do throw {tag := "ARITY"}
  (params.zip args).mapM fun ((_, ty), value) => checkArgument ty value

/-- `UnitK.prepareRun` with `Value`s instead of text. -/
def prepareValues (unit : UnitK) (name : String) (fixedArgs : List Value) :
    Except Issue (List Value → Nat → Except Issue (Value × Nat)) := do
  let some d := unit.program.find? (fun d => !d.constant && d.name.text == name)
    | throw {tag := "ENTRY", detail := name}
  let fixed ← checkArguments (d.params.take fixedArgs.length) fixedArgs
  let remaining := d.params.drop fixedArgs.length
  return fun args fuel => do
    let values ← checkArguments remaining args
    (invoke ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩ fuel d.name d
      (fixed ++ values)).run fuel

def called (unit : UnitK) (entry : String) (args : List Value) : Work Value :=
  evaluatedWith fun fuel => do (← prepareValues unit entry []) args fuel

def decision (unit : UnitK) (entry : String) (args : List Bool) : Work Bool := do
  match ← called unit ("KernelDecision::" ++ entry) (args.map .truth) with
  | .truth b => return b
  | _ => throw "DECISION_SHAPE"

def vectorArg {α : Type} [ToString α] (xs : List α) : String :=
  "vec[" ++ String.intercalate "," (xs.map toString) ++ "]"

def vectorValue (xs : List Nat) : Value :=
  .vector (xs.map Int.ofNat).toArray

private def natValues (ns : List Nat) : List Value :=
  ns.map (vectorValue ∘ digits)

private def natResult : Value → Work Nat
  | .success (.vector items) => do
    unless items.all (fun n => 0 ≤ n && n.toNat < radix) do throw "NAT_DIGIT_SHAPE"
    return fromDigits (items.toList.map Int.toNat)
  | .failure reason => throw ("NAT_DIGIT_" ++ reason)
  | _ => throw "NAT_DIGIT_RESULT"

def computeNat (unit : UnitK) (entry : String) (args : List String) : Work Nat := do
  natResult (← evaluated unit entry args)

private def calledNat (unit : UnitK) (entry : String) (args : List Value) : Work Nat := do
  natResult (← called unit entry args)

private def sum (unit : UnitK) (a b : Nat) : Work Nat :=
  calledNat unit "KernelSum::sumDigits" (natValues [a, b])

def le (unit : UnitK) (a b : Nat) : Work Bool := do
  match ← called unit "KernelSum::lessOrEqual" (natValues [a, b]) with
  | .success (.truth result) => return result
  | .failure reason => throw ("NAT_DIGIT_" ++ reason)
  | _ => throw "NAT_DIGIT_RESULT"

def evalLin (unit : UnitK) (term : Lin) (values : Assignment) : Work Nat := do
  let pairs := term.coeff.zip values
  let coeffs := pairs.map (digits ∘ Prod.fst)
  let width := digitWidth coeffs
  unless pairs.length ≤ maxSlots && width * pairs.length ≤ maxVectorItems do throw "VECTOR_LIMIT"
  let coefficients := coeffs.flatMap (paddedDigits width)
  let valuation := pairs.flatMap fun (_, v) => bitsLE 32 v
  calledNat unit "KernelWitness::scalar"
    [vectorValue (digits term.bias), vectorValue coefficients, vectorValue valuation,
      .num (Int.ofNat width), .num (Int.ofNat pairs.length)]

private def compileFormula (depth : Nat) (atoms : Array Row) (f : Formula) :
    Work (List Int × Array Row) := fun budget =>
  if depth == 0 then .error "FORMULA_DEPTH"
  else do
    let (_, remaining) ← charge.run budget
    match f with
    | .lit b => .ok (([if b then 1 else 0], atoms), remaining)
    | .test r =>
      if atoms.size < maxVectorItems then .ok (([-1 - Int.ofNat atoms.size], atoms.push r), remaining)
      else .error "VECTOR_LIMIT"
    | .neg a =>
      let ((code, next), left) ← (compileFormula (depth - 1) atoms a).run remaining
      if code.length < maxVectorItems then .ok ((code ++ [2], next), left)
      else .error "VECTOR_LIMIT"
    | .both a b | .either a b =>
      let ((lhs, middle), afterLeft) ← (compileFormula (depth - 1) atoms a).run remaining
      let ((rhs, next), afterRight) ← (compileFormula (depth - 1) middle b).run afterLeft
      let opcode := match f with | .both .. => 3 | _ => 8196
      if lhs.length + rhs.length + 1 ≤ maxVectorItems then
        .ok ((lhs ++ [opcode + Int.ofNat rhs.length + 1] ++ rhs, next), afterRight)
      else .error "VECTOR_LIMIT"

private def atomRows : Formula → List Row
  | .lit _ => []
  | .test r => [r]
  | .neg a => atomRows a
  | .both a b | .either a b => atomRows a ++ atomRows b

private def instructionLayout (index : Nat) : Formula → List Int
  | .lit b => [if b then 1 else 0]
  | .test _ => [-1 - Int.ofNat index]
  | .neg a => instructionLayout index a ++ [2]
  | .both a b =>
    let rhs := instructionLayout (index + (atomRows a).length) b
    instructionLayout index a ++ [3 + Int.ofNat rhs.length + 1] ++ rhs
  | .either a b =>
    let rhs := instructionLayout (index + (atomRows a).length) b
    instructionLayout index a ++ [8196 + Int.ofNat rhs.length + 1] ++ rhs

private theorem compileFormulaLayout (f : Formula) (depth : Nat) (atoms : Array Row)
    (budget left : Budget) (code : List Int) (next : Array Row)
    (accepted : (compileFormula depth atoms f).run budget = .ok ((code, next), left)) :
    code = instructionLayout atoms.size f ∧ next.toList = atoms.toList ++ atomRows f := by
  induction f generalizing depth atoms budget left code next
  all_goals
    simp only [StateT.run, compileFormula] at accepted
    split at accepted <;> try contradiction
    cases charged : charge budget <;> simp only [charged, Bind.bind, Except.bind] at accepted <;>
      try contradiction
    rename_i chargedPair
    rcases chargedPair with ⟨_, rest⟩
  case lit.isFalse.ok =>
    cases accepted
    simp [instructionLayout, atomRows]
  case test.isFalse.ok =>
    split at accepted
    · cases accepted
      simp [instructionLayout, atomRows]
    · contradiction
  case neg.isFalse.ok =>
    rename_i a ih nonzero marker
    cases done : compileFormula (depth - 1) atoms a rest with
    | error _ => simp [done] at accepted
    | ok triple =>
      obtain ⟨⟨inner, result⟩, after⟩ := triple
      simp only [done] at accepted
      split at accepted
      · have ⟨instructions, rows⟩ := ih _ _ _ _ _ _ done
        cases accepted
        simp [instructionLayout, atomRows, instructions, rows]
      · contradiction
  case both.isFalse.ok | either.isFalse.ok =>
    rename_i a b ihA ihB nonzero marker
    cases first : compileFormula (depth - 1) atoms a rest with
    | error _ => simp [first] at accepted
    | ok triple =>
      obtain ⟨⟨lhs, middle⟩, afterLeft⟩ := triple
      cases second : compileFormula (depth - 1) middle b afterLeft with
      | error _ => simp [first, second] at accepted
      | ok triple =>
        obtain ⟨⟨rhs, result⟩, afterRight⟩ := triple
        simp only [first, second] at accepted
        split at accepted
        · have ⟨instructionsA, rowsA⟩ := ihA _ _ _ _ _ _ first
          have ⟨instructionsB, rowsB⟩ := ihB _ _ _ _ _ _ second
          have size : middle.size = atoms.size + (atomRows a).length := by
            simpa using congrArg List.length rowsA
          cases accepted
          simp [instructionLayout, atomRows, instructionsA, instructionsB, size, rowsA,
            rowsB, List.append_assoc]
        · contradiction

private theorem layoutAtomCodes (f : Formula) (start : Nat) :
    (instructionLayout start f).filter (fun op => op < 0) =
      (List.range' start (atomRows f).length).map (fun i => -1 - Int.ofNat i) := by
  induction f generalizing start with
  | lit b => cases b <;> simp [instructionLayout, atomRows]
  | test r =>
    have negative : (-1 : Int) - (start : Int) < 0 := by omega
    simp [instructionLayout, atomRows, negative]
  | neg a ih =>
    simp [instructionLayout, atomRows, ih]
  | both a b ihA ihB =>
    have positive : ¬ (3 : Int) + ((instructionLayout (start + (atomRows a).length)
        b).length : Int) + 1 < 0 := by omega
    simp [instructionLayout, atomRows, positive, ihA, ihB, ← List.map_append]
  | either a b ihA ihB =>
    have positive : ¬ (8196 : Int) + ((instructionLayout (start + (atomRows a).length)
        b).length : Int) + 1 < 0 := by omega
    simp [instructionLayout, atomRows, positive, ihA, ihB, ← List.map_append]

private theorem compiledAtomCodes (f : Formula) (depth : Nat) (budget left : Budget)
    (code : List Int) (atoms : Array Row)
    (accepted : (compileFormula depth #[] f).run budget = .ok ((code, atoms), left)) :
    atoms.toList = atomRows f ∧
      code.filter (fun op => op < 0) =
        (List.range' 0 atoms.size).map (fun i => -1 - Int.ofNat i) := by
  have ⟨layout, rows⟩ := compileFormulaLayout f depth #[] budget left code atoms accepted
  have table : atoms.toList = atomRows f := by simpa using rows
  have size : atoms.size = (atomRows f).length := by simpa using congrArg List.length table
  exact ⟨table, by simpa [layout, size] using layoutAtomCodes f 0⟩

private def circuitBatches (code : List Int) : Array Nat :=
  let (_, sizes) := code.foldr (fun op (next, sizes) =>
    let size := if op < 0 then 1 else min (next + 1) 32
    (size, size :: sizes)) (0, [0])
  sizes.toArray

def runCircuit (unit : UnitK) (code : List Int) (testAtom : Nat → Work Bool) :
    Work Bool := do
  let run ← match prepareValues unit "KernelCircuit::proceed" [.vector code.toArray] with
    | .ok run => pure run
    | .error issue => throw issue.tag
  let batches := circuitBatches code
  let length := Int.ofNat code.length
  let mut pc : Int := 0
  let mut head : Int := -1
  for _ in [:code.length + 1] do
    let some batch := batches[pc.toNat]? | throw "CIRCUIT_SHAPE"
    let result ← evaluatedWith (run [.num pc, .num head, .num (Int.ofNat batch)])
    let .success (.record "KernelOpcodes::State"
        [("pc", .num next), ("value", .num value), ("request", .num atom)]) := result
      | throw "CIRCUIT_SHAPE"
    unless pc ≤ next && next ≤ length && (-1 : Int) ≤ value && value ≤ 1 &&
        (-1 : Int) ≤ atom do throw "CIRCUIT_SHAPE"
    if atom >= 0 then
      unless pc < next && value == -1 do throw "CIRCUIT_SHAPE"
      head := if ← testAtom atom.toNat then 1 else 0
    else if next == length then
      unless value >= 0 do throw "CIRCUIT_SHAPE"
      return value == 1
    else
      unless pc < next do throw "CIRCUIT_SHAPE"
      head := value
    pc := next
  throw "CIRCUIT_SHAPE"

/-- What is left of `room` instructions once `f` is compiled, if it can be: the circuit takes
its code as one vector, one instruction for each node. -/
def circuitRoom : Nat → Nat → Formula → Option Nat
  | 0, _, _ => none
  | _ + 1, 0, _ => none
  | _ + 1, room + 1, .lit _ => some room
  | _ + 1, room + 1, .test _ => some room
  | depth + 1, room + 1, .neg a => circuitRoom depth room a
  | depth + 1, room + 1, .both a b | depth + 1, room + 1, .either a b =>
    (circuitRoom depth room a).bind fun left => circuitRoom depth left b

/-- A formula too large for the circuit: its operators are walked here, and the K/2 program
still computes each comparison. Both stop as soon as one side decides. -/
def walkFormula (atom : Row → Work Bool) : Formula → Work Bool
  | .lit b => do charge; return b
  | .test r => do charge; atom r
  | .neg a => do charge; return !(← walkFormula atom a)
  | .both a b => do
    charge
    if ← walkFormula atom a then walkFormula atom b else return false
  | .either a b => do
    charge
    if ← walkFormula atom a then return true else walkFormula atom b

/-- The value of `f` on values of the right shape: by the circuit if it can hold `f`. -/
def checkShaped (unit : UnitK) (f : Formula) (values : Assignment) : Work Bool :=
  let atom := fun (row : Row) => do
    le unit (← evalLin unit row.lhs values) (← evalLin unit row.rhs values)
  if (circuitRoom maxPilotFormulaDepth maxVectorItems f).isNone then
    walkFormula atom f
  else do
    let (code, atoms) ← compileFormula maxPilotFormulaDepth #[] f
    runCircuit unit code fun i => do
      let some row := atoms[i]? | throw "CIRCUIT_SHAPE"
      atom row

def checkWitness (unit : UnitK) (f : Formula) (width : Nat) (values : Assignment) :
    Work Bool := do
  unless witnessShape width values do throw "WITNESS_SHAPE"
  checkShaped unit f values

private def columnArgs (lhs rhs weights : List Nat) (strict : Bool) : Work (List Value) := do
  let left := lhs.map digits
  let right := rhs.map digits
  let width := digitWidth (left ++ right)
  unless width * weights.length ≤ maxVectorItems do throw "VECTOR_LIMIT"
  let flatten := fun (side : List (List Nat)) =>
    side.flatMap (paddedDigits width)
  return [vectorValue (flatten left), vectorValue (flatten right), vectorValue weights,
    .num (Int.ofNat width), .truth strict]

def compareColumn (unit : UnitK) (lhs rhs weights : List Nat) (strict : Bool) :
    Work Bool := do
  let args ← columnArgs lhs rhs weights strict
  match ← called unit "KernelColumns::compare" args with
  | .success (.truth result) => return result
  | .failure _ => throw "WEIGHTS_SHAPE"
  | _ => throw "NAT_DIGIT_RESULT"

def closeBranch (unit : UnitK) (rows : Formula.Branch) (weights : List Nat) :
    Work Bool := do
  unless rows.length == weights.length && weights.sum ≤ maxCopies do throw "WEIGHTS_SHAPE"
  let active := (rows.zip weights).filter (fun (_, count) => count != 0)
  let rows := active.map Prod.fst
  let weights := active.map Prod.snd
  unless ← compareColumn unit (rows.map (·.lhs.bias)) (rows.map (·.rhs.bias)) weights true do
    return false
  let lhsLen : Nat := rows.foldl (fun w (row : Row) => max w row.lhs.coeff.length) 0
  let rhsLen : Nat := rows.foldl (fun w (row : Row) => max w row.rhs.coeff.length) 0
  if lhsLen < rhsLen then return false
  for i in [:rhsLen] do
    let lhs := rows.map (fun row => row.lhs.coeff[i]?.getD 0)
    let rhs := rows.map (fun row => row.rhs.coeff[i]?.getD 0)
    unless ← compareColumn unit lhs rhs weights false do return false
  return true

def fromCheck {α : Type} (result : Except String α) : Control α := do
  match result with
  | .ok value => return value
  | .error "BRANCH_LIMIT" => block "BRANCH_LIMIT"
  | .error "WEIGHTS_SHAPE" => rejectCertificate "WEIGHTS_SHAPE"
  | .error "WITNESS_SHAPE" => rejectCertificate "WITNESS_SHAPE"
  | .error "PRIMITIVE_CALLS" => block "K2_PILOT_LIMIT" "PRIMITIVE_CALLS"
  | .error "PILOT_STEPS" => block "K2_PILOT_LIMIT" "PILOT_STEPS"
  | .error "EVAL_LIMIT" => block "K2_PILOT_LIMIT" "EVAL_LIMIT"
  | .error "VECTOR_LIMIT" => block "K2_PILOT_LIMIT" "VECTOR_LIMIT"
  | .error "FORMULA_DEPTH" => block "K2_PILOT_LIMIT" "FORMULA_DEPTH"
  | .error reason => block "K2_PILOT_CHECKER" reason

def consume {α : Type} (remaining : IO.Ref Budget) (work : Work α) : Control α := do
  let (value, left) ← fromCheck (work.run (← remaining.get))
  remaining.set left
  return value

def closePaths (unit : UnitK) (remaining : IO.Ref Budget) (label : String)
    (rows : Formula.Branches) (weights : Formula.Weights) : Control Unit := do
  unless admissibleWeights rows weights do rejectCertificate "WEIGHTS_SHAPE"
  for (branch, ws) in rows.zip weights do
    unless ← consume remaining (closeBranch unit branch ws) do
      rejectCertificate s!"K2_PILOT_CLOSURE {label}"

def pilotEvidence (unit : UnitK) (remaining : IO.Ref Budget) (label : String)
    (q : Formula) (width : Nat) (e : Evidence) :
    Control Unit := do
  match e with
  | .unknown => pure ()
  | .closed weights =>
    unless q.bounded do block "BRANCH_LIMIT"
    closePaths unit remaining label (q.branches true) weights
  | .split tree weights =>
    unless treesFit [e] && (splitWork tree q maxSplitWork).isSome do block "BRANCH_LIMIT"
    let some rows := Split.paths [] q tree | rejectCertificate "SPLIT_SHAPE"
    closePaths unit remaining label rows weights
  | .witness values =>
    unless ← consume remaining (checkWitness unit q width values) do
      rejectCertificate s!"K2_PILOT_WITNESS {label}"

def pilotCheck (unit : UnitK) (remaining : IO.Ref Budget) (o : Obligation) (r : Record) :
    Control Bool := do
  if o.tableProfile && o.slots > maxSlots then
    let .unknown := r.domain | block "INPUT_LIMIT" r.name
    let .unknown := r.violation | block "INPUT_LIMIT" r.name
    let .unknown := r.undefinedPost | block "INPUT_LIMIT" r.name
    let .unknown := r.ambiguous | block "INPUT_LIMIT" r.name
    unless r.alternative.isNone do rejectCertificate "ALTERNATIVE_SHAPE"
    return false
  unless treesFit r.answers do block "BRANCH_LIMIT" r.name
  for (label, q, e) in [("domain_inhabited", o.model.domain, r.domain),
      ("total_correctness", o.model.violation, r.violation),
      ("postconditions_defined", o.model.undefinedPost, r.undefinedPost),
      ("result_uniqueness", o.model.ambiguous, r.ambiguous)] do
    pilotEvidence unit remaining s!"{r.name}/{label}" q o.slots e
  match o.alternative r.violation, r.alternative with
  | some q, some e => pilotEvidence unit remaining s!"{r.name}/alternative" q o.slots e
  | none, none => pure ()
  | _, _ => rejectCertificate "ALTERNATIVE_SHAPE"
  let inhabited := match r.domain with | .witness _ => true | _ => false
  consume remaining (decision unit "strict"
    [inhabited, r.violation.isClosed, r.undefinedPost.isClosed, r.ambiguous.isClosed])

/-- What one check may take, out of what is left of the run. -/
def ownBudget (left : Budget) : Budget :=
  {calls := min left.calls maxPilotWorkItems, steps := min left.steps maxPilotSteps}

/-- The limit belongs to this function alone: it does not come from the end of the run's budget. -/
def ownLimit (left : Budget) (failure : Failure) : Bool :=
  failure.issue.tag == "K2_PILOT_LIMIT" &&
  !(failure.issue.detail == "PILOT_STEPS" && left.steps < maxPilotSteps) &&
  !(failure.issue.detail == "PRIMITIVE_CALLS" && left.calls < maxPilotWorkItems)

/-- `check` with its own budget, charged to the budget of the run. A failed check does not say
what it had used, so it is charged the whole of it. -/
def budgeted {α : Type} (run : IO.Ref Budget) (check : IO.Ref Budget → Control α) : Control α := do
  let left ← run.get
  let own := ownBudget left
  let remaining ← IO.mkRef own
  let result : Except Failure α ← (check remaining).run
  let unused ← remaining.get
  let after : Budget := match result with
    | .error _ => ⟨0, 0⟩
    | .ok _ => unused
  run.set {calls := left.calls - (own.calls - after.calls),
           steps := left.steps - (own.steps - after.steps)}
  match result with
  | .ok value => return value
  | .error failure => throw {failure with oneFunction := ownLimit left failure}

/-- Names the function of a K/2 limit: `met` collects those that stayed unchecked, and the limit
that ends the run takes them all. -/
def naming {α : Type} (met : IO.Ref (List (String × String))) (name : String)
    (check : Control α) : Control α := do
  let result : Except Failure α ← check.run
  match result with
  | .ok value => return value
  | .error failure =>
    let entry := (name, failure.issue.detail)
    let earlier := (← met.get).filter (·.1 != name)
    if failure.issue.tag != "K2_PILOT_LIMIT" then throw failure
    else if failure.oneFunction then
      met.set (earlier ++ [entry])
      throw failure
    else throw {failure with limited := entry :: earlier}

def preparePilot (unit : UnitK) (budget : Budget := pilotRunBudget) :
    IO (Obligation → Record → Control Bool) := do
  let (run, met) ← (do return (← IO.mkRef budget, ← IO.mkRef []) :
    IO (IO.Ref Budget × IO.Ref (List (String × String))))
  return fun o r => naming met o.decl.name.text <|
    budgeted run fun remaining => pilotCheck unit remaining o r

def loadPilot : Control UnitK := do
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    block "TOOLCHAIN_MISMATCH" "K/2 pilot"
  let modules ← pilotModules.mapM fun (name, expected) => do
    let path := "examples-noyau/" ++ name
    let text ← readRegular (System.FilePath.mk path)
    unless (← sha256 text) == expected do block "K2_PILOT_SOURCE" path
    match parseSource path text with
    | .ok source => pure source
    | .error issue => block "K2_PILOT_SOURCE" s!"{path}: {issue}"
  -- The program that runs is `pilotUnit`, the one `PilotSound` is about. The files
  -- only have to compile to the same program.
  match build modules with
  | .ok unit =>
    unless unit.render == pilotUnit.render do block "K2_PILOT_SOURCE" "compiled program"
    return pilotUnit
  | .error issue => block "K2_PILOT_SOURCE" (toString issue)

def pilotLimits : Pendula.Diagnostics.PilotLimits :=
  ⟨maxPilotSteps, maxPilotCallSteps, maxPilotWorkItems, maxPilotFormulaDepth⟩

end Pendula.Proof.Pilot
