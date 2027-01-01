import Pendula.Proof.Semantics
import Pendula.Proof.Split

set_option autoImplicit false

namespace Pendula.Proof

def maxTreeNodes := 8192 -- nodes of the case splits of one function, over all its goals

-- A split in a certificate is its shape in preorder: "N" for a node, then its two sides, and
-- "L" for a leaf. Flat, so that reading it never goes deeper than the budget of nodes.
def Split.code : Split → List Char → List Char
  | .leaf, rest => 'L' :: rest
  | .node yes no, rest => 'N' :: yes.code (no.code rest)

def Split.ofCode (text : String) : Option Split := do
  guard (text.length ≤ maxTreeNodes)
  let [s] ← text.toList.reverse.foldlM (init := []) fun (stack : List Split) (c : Char) =>
      match c, stack with
      | 'L', rest => some (.leaf :: rest)
      | 'N', yes :: no :: rest => some (.node yes no :: rest)
      | _, _ => none
    | none
  return s

instance : Lean.ToJson Split := ⟨fun s => .str (String.ofList (s.code []))⟩
instance : Lean.FromJson Split := ⟨fun j => do
  let some s := Split.ofCode (← j.getStr?) | throw "split"
  return s⟩

-- The only proof instructions are natural numbers: a valuation, or one
-- nonnegative combination of inequalities per branch. No Lean source or names.
inductive Evidence where
  | witness (values : Assignment)
  | closed (weights : Formula.Weights)
  | unknown
  deriving Lean.ToJson, Lean.FromJson, Inhabited

structure Record where
  name : String
  domain : Evidence
  violation : Evidence
  undefinedPost : Evidence
  ambiguous : Evidence
  alternative : Option Evidence
  deriving Lean.ToJson, Lean.FromJson

/-- What is left of `room` formula nodes after splitting `f` along `s`, or `none` if that is
more. Listing the paths of a split walks the formula at each node, before anything is
checked, so a small certificate could otherwise keep a checker at work for hours. It stops
where the room runs out. A split that asks for an inequality where none is left is not
counted further: `Split.paths` refuses it. -/
def splitWork : Split → Formula → Nat → Option Nat
  | .leaf, _, room => some room
  | .node yes no, f, room => match Split.first f with
    | none => some room
    | some r => match chargeNodes (formulaSize f) room with
      | none => none
      | some room => match splitWork yes (Split.subst r true f) room with
        | none => none
        | some room => splitWork no (Split.subst r false f) room

structure Certificate where
  format : String
  snapshot : String
  subject : String
  records : List Record
  deriving Lean.ToJson, Lean.FromJson

def formatVersion := "pendula-proof/2.1:library:strict:axioms=none"
def recordFormatVersion := "pendula-proof/2.2:library:strict:records:axioms=none"
def tableFormatVersion := "pendula-proof/2.3:library:strict:tables:axioms=none"

def formatFor (f : Snapshot.Frozen) : String :=
  if !f.unit.tables.isEmpty then tableFormatVersion
  else if f.unit.records.isEmpty then formatVersion else recordFormatVersion

def maxCertificateBytes := 1048576
def maxCopies := 256
def maxSlots := 32
def maxBranches := 256
def maxRows := 96
def maxFormulaNodes := 8192
def maxBoundPairs := 1024
def maxKernelSteps := 20000000 -- for each function checked
def maxRunAllocations := 1000000000 -- for all the checks of a run together
def maxKernelDepth := 4096
-- Formula nodes that the splitting of one goal walks. The largest seen is 2.6 million
-- (the approval flow of issue 59, 333 tree nodes on a formula of 2.5 million).
def maxSplitWork := 10000000

def Certificate.encode (c : Certificate) : String := (Lean.toJson c).compress

-- Parsing 400,000 digits takes about a minute, and writing `1e100000` back, 8
-- characters, takes seconds: `decode` refuses such numbers before parsing. The
-- largest number that a certificate can use, 4294967295, has 10 digits.
def maxNumberLength : Nat := 20

/-- Whether some number of this JSON text, strings left out, is longer than the
limit or has an exponent. -/
def longNumber (text : String) : Bool :=
  let step := fun (inString, escaped, length, found) (c : Char) =>
    if inString then
      (escaped || c != '"', !escaped && c == '\\', 0, found)
    else if c.isDigit || (length > 0 && ['.', 'e', 'E', '+', '-'].contains c) then
      let exponent := length > 0 && (c == 'e' || c == 'E')
      (false, false, length + 1, found || length ≥ maxNumberLength || exponent)
    else (c == '"', false, 0, found)
  (text.foldl step (false, false, 0, false)).2.2.2

def Certificate.decode (text : String) (expected : Option String := none) : Except String Certificate := do
  if text.utf8ByteSize > maxCertificateBytes then throw "CERT_SIZE"
  if longNumber text then throw "CERT_NUMBER"
  let c : Certificate ← Lean.Json.parse text >>= Lean.fromJson?
  unless c.encode == text do throw "CERT_NONCANONICAL"
  unless [formatVersion, recordFormatVersion, tableFormatVersion].contains c.format &&
      expected.all (· == c.format) do throw "CERT_PROFILE"
  return c

def Obligation.slots (o : Obligation) := o.decl.totalSlots

def witnessShape (width : Nat) (values : Assignment) : Bool :=
  width ≤ maxSlots && values.length == width && values.all (· ≤ 4294967295)

-- Freeze just the inputs of a failed execution. The result slots stay free:
-- impossible postconditions must not be confused with a bad implementation.
def Obligation.alternative (o : Obligation) (failure : Evidence) : Option Formula := do
  let .witness values := failure | none
  guard (o.model.domain.eval values)
  let mut fixed := o.model.domain
  for i in [:o.decl.inputSlots] do
    let n ← values[i]?
    fixed := .both fixed (.both (.test ⟨.var i, .const n⟩) (.test ⟨.const n, .var i⟩))
  return .both fixed (o.model.left.query fun e => .lit e.accepted)

-- Bound intermediate products as well as the final number of branches.
private def dimensions (f : Formula) (want : Bool) : StateT Nat Option (Nat × Nat) := do
  let fuel ← get
  guard (fuel > 0)
  set (fuel - 1)
  match f with
  | .test _ => return (1, 1)
  | .lit b => return (if b == want then 1 else 0, 0)
  | .neg a => dimensions a (!want)
  | .both a b | .either a b =>
    let (x, m) ← dimensions a want
    let (y, n) ← dimensions b want
    let conjunction := match f with | .both .. => want | _ => !want
    let size := if conjunction then (x * y, m + n) else (x + y, max m n)
    guard (size.1 ≤ maxBranches && size.2 ≤ maxRows)
    return size

def Formula.bounded (f : Formula) : Bool :=
  ((dimensions f true).run' maxFormulaNodes).isSome

def admissibleWeights (rows : Formula.Branches) (ws : Formula.Weights) : Bool :=
  rows.length == ws.length &&
    (rows.zip ws).all fun (rs, ns) => rs.length == ns.length && ns.sum ≤ maxCopies

end Pendula.Proof
