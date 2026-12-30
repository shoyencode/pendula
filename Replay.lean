import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Pendula

abbrev I32 := { n : Int // -2147483648 ≤ n ∧ n ≤ 2147483647 }

inductive Operand where
  | a | b

def readOperand (op : Operand) (a b : I32) : I32 :=
  match op with
  | .a => a
  | .b => b

structure SelectGE where
  yes : Operand
  no : Operand

def guardGE (a b : I32) : Prop := b.val ≤ a.val

def eval (p : SelectGE) (a b : I32) : I32 :=
  if b.val ≤ a.val then readOperand p.yes a b else readOperand p.no a b

def post (a b r : I32) : Prop :=
  (a.val ≤ r.val ∧ b.val ≤ r.val) ∧ (r = a ∨ r = b)

def correct (p : SelectGE) : Prop := ∀ a b : I32, post a b (eval p a b)

-- The goal is fixed by the reference, never by the proof payload.
def expected : Prop := Nonempty I32 ∧ correct ⟨.a, .b⟩

theorem splitGE (yes no : Operand)
    (positive : ∀ a b : I32, guardGE a b → post a b (readOperand yes a b))
    (negative : ∀ a b : I32, ¬ guardGE a b → post a b (readOperand no a b)) :
    Nonempty I32 ∧ correct ⟨yes, no⟩ := by
  refine ⟨⟨⟨0, by decide⟩⟩, ?_⟩
  intro a b
  unfold eval
  split
  · exact positive a b ‹_›
  · exact negative a b ‹_›

theorem combine (a b r : I32) (ha : a.val ≤ r.val) (hb : b.val ≤ r.val)
    (member : r = a ∨ r = b) : post a b r := ⟨⟨ha, hb⟩, member⟩

-- Lean 4.37.1's Int.le_total and Int.le_refl transitively use propext.
-- Derive signed totality from natural order for the axiom-free J1a profile.
private theorem nonnegDiff {m n : Nat} (h : m ≤ n) : (Int.subNatNat n m).NonNeg := by
  have zero : m - n = 0 := by
    induction h with
    | refl => exact Nat.sub_self _
    | step _ ih => exact congrArg Nat.pred ih
  unfold Int.subNatNat
  rw [zero]
  exact Int.NonNeg.mk _

private theorem ofNatLE {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  cases m with
  | zero => exact Int.NonNeg.mk _
  | succ _ => exact nonnegDiff h

private theorem signedTotal (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact (Nat.le_total m n).imp ofNatLE ofNatLE
    | negSucc _ => exact Or.inr (Int.NonNeg.mk _)
  | negSucc m =>
    cases b with
    | ofNat _ => exact Or.inl (Int.NonNeg.mk _)
    | negSucc n =>
      exact (Nat.le_total n.succ m.succ).imp (fun h => nonnegDiff h) (fun h => nonnegDiff h)

theorem selfLE (x : I32) : x.val ≤ x.val := (signedTotal x.val x.val).elim id id
theorem reverseLE (a b : I32) (h : ¬ guardGE a b) : a.val ≤ b.val :=
  (signedTotal b.val a.val).resolve_left h
theorem first (a b : I32) : a = a ∨ a = b := Or.inl rfl
theorem second (a b : I32) : b = a ∨ b = b := Or.inr rfl

open Lean

private def operand : String → Except String Expr
  | "a" => .ok (mkConst ``Operand.a)
  | "b" => .ok (mkConst ``Operand.b)
  | _ => .error "K_OPERAND"

private def branch (op : Expr) (positive : Bool) (tokens : List String) :
    Except String Expr := do
  let [left, right, member] := tokens | throw "PROOF_ARITY"
  -- Inside the branch the binders, outermost first, are a, b and the guard.
  let a := mkBVar 2
  let b := mkBVar 1
  let h := mkBVar 0
  let rule : String → Except String Expr
    | "refl-a" => .ok (mkApp (mkConst ``selfLE) a)
    | "refl-b" => .ok (mkApp (mkConst ``selfLE) b)
    | "guard" => .ok h
    | "reverse" => .ok (mkApp3 (mkConst ``reverseLE) a b h)
    | "first" => .ok (mkApp2 (mkConst ``first) a b)
    | "second" => .ok (mkApp2 (mkConst ``second) a b)
    | "?" => .error "INDETERMINATE_OPEN_GOAL"
    | _ => .error "PROOF_RULE"
  let result := mkApp3 (mkConst ``readOperand) op a b
  let body := mkApp6 (mkConst ``combine) a b result (← rule left) (← rule right) (← rule member)
  let ge := mkApp2 (mkConst ``guardGE) (mkBVar 1) (mkBVar 0)
  let condition := if positive then ge else mkApp (mkConst ``Not) ge
  return mkLambda `a .default (mkConst ``I32) <|
    mkLambda `b .default (mkConst ``I32) <|
    mkLambda `h .default condition body

private def decode (text : String) : Except String Expr := do
  let lines := (text.replace "\r\n" "\n").dropSuffix "\n" |>.toString
  let [program, contract, root, pos, neg] := lines.splitOn "\n" | throw "CERT_FORMAT"
  let ["pendula-k/1", "max-i32", "if-ge", yes, no] := program.splitOn " "
    | throw "K_SUBJECT"
  unless contract == "contract/1 MAX-1 MAX-2" do throw "CONTRACT_MISMATCH"
  if root == "solver/1 success" then throw "INDETERMINATE_NO_TERM"
  unless root == "proof/1 split-ge" do throw "PROOF_ROOT"
  let "then" :: t := pos.splitOn " " | throw "PROOF_BRANCH"
  let "else" :: f := neg.splitOn " " | throw "PROOF_BRANCH"
  let y ← operand yes
  let n ← operand no
  return mkApp4 (mkConst ``splitGE) y n (← branch y true t) (← branch n false f)

private def replay (env : Environment) (term : Expr) : Except String Environment := do
  let decl := Declaration.thmDecl {
    name := `Pendula.replayed, levelParams := [], type := mkConst ``expected, value := term
  }
  match env.addDeclCore 1000000 512 decl none (doCheck := true) with
  | .error .deterministicTimeout => throw "INDETERMINATE_STEPS"
  | .error .excessiveMemory => throw "INDETERMINATE_MEMORY"
  | .error .deepRecursion => throw "INDETERMINATE_DEPTH"
  | .error .interrupted => throw "INDETERMINATE_INTERRUPTED"
  | .error (.appTypeMismatch ..) => throw "KERNEL_BRANCH"
  | .error (.declTypeMismatch ..) => throw "KERNEL_SUBJECT"
  | .error _ => throw "KERNEL_REJECTED"
  | .ok checked => return checked

private def readCertificate (path : System.FilePath) : IO ByteArray :=
  IO.FS.withFile path .read fun file => do
    let mut bytes := ByteArray.empty
    while bytes.size ≤ 1024 do
      let chunk ← file.read (1025 - bytes.size).toUSize
      if chunk.isEmpty then break
      bytes := bytes ++ chunk
    return bytes

run_cmd do
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throwError "TOOLCHAIN_MISMATCH"
  let some path ← IO.getEnv "PENDULA_CERT" | throwError "INDETERMINATE_NO_CERT"
  let bytes ← match ← (readCertificate path).toBaseIO with
    | .ok data => pure data
    | .error e => throwError "INDETERMINATE_IO: {e.toString}"
  if bytes.size > 1024 then throwError "CERT_SIZE"
  let some text := String.fromUTF8? bytes | throwError "CERT_ENCODING"
  let result := decode text >>= replay (← getEnv)
  match result with
  | .error reason => throwError "{reason}"
  | .ok checked =>
    setEnv checked
    let axioms ← Lean.collectAxioms `Pendula.replayed
    unless axioms.isEmpty do throwError "AXIOMS_FORBIDDEN {axioms}"
    IO.println s!"PENDULA J1a K/1 max-i32 if-ge a b MAX-1 MAX-2 CHECKED axioms={axioms} lean={Lean.versionString} publication=NO"

end Pendula
