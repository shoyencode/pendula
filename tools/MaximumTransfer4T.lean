import Pendula.Eval

set_option autoImplicit false

namespace Pendula.MaximumTransfer4T

abbrev I32 := { n : Int // -2147483648 ≤ n ∧ n ≤ 2147483647 }

inductive Arg where
  | a | b

def Arg.get (arg : Arg) (a b : I32) : I32 :=
  match arg with
  | .a => a
  | .b => b

inductive Comparison where
  | signedGE | signedLT | unsignedLT

-- Interpret the same I32 bits as an unsigned integer.
def unsigned (x : I32) : Int :=
  if x.val < 0 then x.val + 4294967296 else x.val

def Comparison.holds (cmp : Comparison) (a b : I32) : Prop :=
  match cmp with
  | .signedGE => b.val ≤ a.val
  | .signedLT => a.val < b.val
  | .unsignedLT => unsigned a < unsigned b

instance (cmp : Comparison) (a b : I32) : Decidable (cmp.holds a b) := by
  cases cmp <;> unfold Comparison.holds <;> infer_instance

structure Block where
  cmp : Comparison
  onTrue : Arg
  onFalse : Arg

def before : Block := ⟨.signedGE, .a, .b⟩

def after : Block := ⟨.signedLT, before.onFalse, before.onTrue⟩

def unsignedAfter : Block := { after with cmp := .unsignedLT }

def Block.select (block : Block) (a b : I32) : I32 :=
  if block.cmp.holds a b then block.onTrue.get a b else block.onFalse.get a b

abbrev Upper (a b r : I32) : Prop := a.val ≤ r.val ∧ b.val ≤ r.val
abbrev Member (a b r : I32) : Prop := r.val = a.val ∨ r.val = b.val

inductive Outcome where
  | returned (r : I32)
  | rejectedUpper
  | rejectedMember

def Block.run (block : Block) (a b : I32) : Outcome :=
  let r := block.select a b
  if Upper a b r then
    if Member a b r then .returned r else .rejectedMember
  else .rejectedUpper

def Preserves (source target : Block) : Prop :=
  ∀ a b : I32, ∃ r : I32,
    source.run a b = .returned r ∧ target.run a b = .returned r ∧ Upper a b r ∧ Member a b r

theorem select_preserved (a b : I32) : after.select a b = before.select a b := by
  change (if Comparison.signedLT.holds a b then b else a) =
    (if Comparison.signedGE.holds a b then a else b)
  cases Int.lt_or_le a.val b.val with
  | inl h =>
    rw [ite_eq_left (show Comparison.signedLT.holds a b from h),
      ite_eq_right (show ¬ Comparison.signedGE.holds a b from Int.not_le.mpr h)]
  | inr h =>
    rw [ite_eq_right (show ¬ Comparison.signedLT.holds a b from Int.not_lt.mpr h),
      ite_eq_left (show Comparison.signedGE.holds a b from h)]

theorem before_contract (a b : I32) :
    Upper a b (before.select a b) ∧ Member a b (before.select a b) := by
  let r := if Comparison.signedGE.holds a b then a else b
  change Upper a b r ∧ Member a b r
  dsimp only [r]
  cases Int.lt_or_le a.val b.val with
  | inl h =>
    rw [ite_eq_right (show ¬ Comparison.signedGE.holds a b from Int.not_le.mpr h)]
    exact ⟨⟨Int.le_of_lt h, Int.le_refl _⟩, Or.inr rfl⟩
  | inr h =>
    rw [ite_eq_left (show Comparison.signedGE.holds a b from h)]
    exact ⟨⟨Int.le_refl _, h⟩, Or.inl rfl⟩

theorem signed_preserves : Preserves before after := by
  intro a b
  let r := before.select a b
  obtain ⟨upper, member⟩ := before_contract a b
  have normal : before.run a b = .returned r := by
    unfold Block.run
    rw [ite_eq_left upper, ite_eq_left member]
  refine ⟨r, normal, ?_, upper, member⟩
  unfold Block.run
  rw [select_preserved, ite_eq_left upper, ite_eq_left member]

private def negOne : I32 := ⟨-1, by decide⟩
private def two : I32 := ⟨2, by decide⟩

theorem unsigned_counterexample :
    unsignedAfter.select negOne two = negOne ∧
      Member negOne two negOne ∧ ¬ Upper negOne two negOne ∧
      unsignedAfter.run negOne two = .rejectedUpper :=
  ⟨rfl, Or.inl rfl, by decide, rfl⟩

theorem unsigned_does_not_preserve : ¬ Preserves before unsignedAfter := by
  intro preserves
  obtain ⟨_, _, normal, _, _⟩ := preserves negOne two
  obtain ⟨_, _, _, rejected⟩ := unsigned_counterexample
  rw [rejected] at normal
  cases normal

#print axioms signed_preserves
#print axioms unsigned_counterexample
#print axioms unsigned_does_not_preserve

open Pendula.Front

private def isRef (name : String) : K → Bool
  | .node _ ty (.ref actual) [] => ty == .i32 && actual == name
  | _ => false

private def isBinary (symbol : String) (left right : K → Bool) : K → Bool
  | .node _ ty (.binary actual) [a, b] => ty == .bool && actual == symbol && left a && right b
  | _ => false

private def Arg.name : Arg → String
  | .a => "a"
  | .b => "b"

private def matchesSourceBlock (block : Block) : K → Bool
  | .node _ ty .branch [guard, yes, no] =>
    let cmp := match block.cmp with
      | .signedGE => some ">="
      | .signedLT => some "<"
      | .unsignedLT => none
    ty == .i32 && cmp.any (fun op => isBinary op (isRef "a") (isRef "b") guard) &&
      isRef block.onTrue.name yes && isRef block.onFalse.name no
  | _ => false

private def checkShape (unit : UnitK) : Except String (Decl Ty) := do
  let [d] := unit.program.filter (·.name.text == "Demo::maximum")
    | throw "4T_SHAPE_ENTRY: Demo::maximum"
  unless !d.constant && d.output == .i32 &&
      d.params.map (fun (t, ty) => (t.text, ty)) == [("a", .i32), ("b", .i32)] do
    throw "4T_SHAPE_SIGNATURE: Demo::maximum(a:I32,b:I32) -> I32"
  unless matchesSourceBlock before d.body do
    throw "4T_SHAPE_BODY: Demo::maximum, signed >=, then a, else b"
  let [upper, member] := d.clauses
    | throw "4T_SHAPE_CLAUSES: MAX-1/upper then MAX-2/member"
  unless !upper.pre && upper.label.text == "upper" &&
      isBinary "and" (isBinary ">=" (isRef "result") (isRef "a"))
        (isBinary ">=" (isRef "result") (isRef "b")) upper.expr do
    throw "4T_SHAPE_UPPER: MAX-1/upper"
  unless !member.pre && member.label.text == "member" &&
      isBinary "or" (isBinary "=" (isRef "result") (isRef "a"))
        (isBinary "=" (isRef "result") (isRef "b")) member.expr do
    throw "4T_SHAPE_MEMBER: MAX-2/member"
  return d

private def loadUnit (file text : String) : IO UnitK := do
  match (do build [← parseSource file text]) with
  | .ok unit => return unit
  | .error issue => throw (IO.userError s!"4T_K2: {issue}")

private def checkReturns (unit : UnitK) (a b expected : I32) : IO Unit := do
  let inputs := [toString a.val, toString b.val]
  let observed ← match unit.run "Demo::maximum" inputs with
    | .ok (.num value) => pure value
    | .ok value => throw (IO.userError s!"4T_K2_RETURN: {inputs}, not I32: {value.render}")
    | .error issue => throw (IO.userError s!"4T_K2_RETURN: {inputs}, {issue}")
  let (.returned source, .returned target) := (before.run a b, after.run a b)
    | throw (IO.userError s!"4T_SIGNED_RETURN: {inputs}")
  unless source.val == expected.val && target.val == expected.val && observed == expected.val do
    throw (IO.userError (s!"4T_SIGNED_VALUE: {inputs}, expected {expected.val}, " ++
      s!"before {source.val}, after {target.val}, K/2 {observed}"))

def runExperiment : IO Unit := do
  let file := "examples/Demo.pdl"
  let text ← IO.FS.readFile file
  let unit ← loadUnit file text
  let d ← IO.ofExcept (checkShape unit)
  IO.println "4T_SHAPE_OK: Demo::maximum, MAX-1/upper, MAX-2/member"

  for (original, replacement, expected) in [
      ("if a >= b then a else b", "if a >= b then b else a",
        "4T_SHAPE_BODY: Demo::maximum, signed >=, then a, else b"),
      ("maximum(a: I32, b: I32)", "maximum(b: I32, a: I32)",
        "4T_SHAPE_SIGNATURE: Demo::maximum(a:I32,b:I32) -> I32"),
      ("result >= b;", "result >= a;", "4T_SHAPE_UPPER: MAX-1/upper"),
      ("result = b;", "result = a;", "4T_SHAPE_MEMBER: MAX-2/member")] do
    let changed ← loadUnit file (text.replace original replacement)
    match checkShape changed with
    | .error actual =>
      unless actual == expected do
        throw (IO.userError s!"4T_SHAPE_NEGATIVE: expected {expected}, got {actual}")
    | .ok _ => throw (IO.userError s!"4T_SHAPE_NEGATIVE: expected {expected}, got acceptance")
  IO.println "4T_SHAPE_NEGATIVES_OK: body, parameter order, upper, member"

  checkReturns unit negOne two two
  checkReturns unit two negOne two
  checkReturns unit negOne negOne negOne
  let lo : I32 := ⟨-2147483648, by decide⟩
  let hi : I32 := ⟨2147483647, by decide⟩
  checkReturns unit lo hi hi
  IO.println "4T_SIGNED_OK: both branch directions, equality, I32 bounds"

  let .rejectedUpper := unsignedAfter.run negOne two
    | throw (IO.userError "4T_UNSIGNED: expected MAX-1/upper rejection")
  let selected := unsignedAfter.select negOne two
  unless selected.val == -1 && decide (Member negOne two selected) do
    throw (IO.userError "4T_UNSIGNED: expected -1, satisfying MAX-2/member")
  match unit.checkPost d ["-1", "2"] (.num selected.val) with
  | .error issue =>
    unless issue.tag == "POSTCONDITION" && issue.owner == some "Demo::maximum" &&
        issue.clause.map (·.text) == some "upper" do
      throw (IO.userError s!"4T_K2_UNSIGNED: unexpected diagnostic {issue}")
  | .ok _ => throw (IO.userError "4T_K2_UNSIGNED: expected MAX-1/upper rejection")
  IO.println "4T_UNSIGNED_REJECTED: (-1, 2), selected -1, MAX-1 fails, MAX-2 holds"

end Pendula.MaximumTransfer4T

def main : IO Unit := Pendula.MaximumTransfer4T.runExperiment
