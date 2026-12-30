import Pendula.Proof.Logic

set_option autoImplicit false

namespace Pendula.Proof

structure Number where
  pos : Lin
  neg : Lin
  deriving Inhabited, Lean.ToExpr

namespace Number

def const (n : Int) : Number := ⟨.const n.toNat, .const (-n).toNat⟩
def input (i : Nat) : Number := ⟨.var i, .const 2147483648⟩
def add (a b : Number) : Number := ⟨a.pos.add b.pos, a.neg.add b.neg⟩
def sub (a b : Number) : Number := ⟨a.pos.add b.neg, a.neg.add b.pos⟩
def le (a b : Number) : Formula := .test ⟨a.pos.add b.neg, b.pos.add a.neg⟩
def same (a b : Number) : Formula := .both (a.le b) (b.le a)
def inRange (n : Number) : Formula :=
  .both ((const (-2147483648)).le n) (n.le (const 2147483647))
def value (n : Number) (v : Assignment) : Int :=
  Int.ofNat (n.pos.eval v) - Int.ofNat (n.neg.eval v)

end Number

structure SymbolicEntry where
  key : Number
  quantite : Number
  titulaire : Number
  deriving Inhabited, Lean.ToExpr

namespace SymbolicEntry

def zero : SymbolicEntry := ⟨.const 0, .const 0, .const 0⟩

def same (a b : SymbolicEntry) : Formula :=
  .both (a.key.same b.key) (.both (a.quantite.same b.quantite) (a.titulaire.same b.titulaire))

def inRange (e : SymbolicEntry) : Formula :=
  .both e.key.inRange (.both e.quantite.inRange e.titulaire.inRange)

end SymbolicEntry

structure SymbolicTable where
  length : Lin
  first : SymbolicEntry
  second : SymbolicEntry
  deriving Inhabited, Lean.ToExpr

namespace SymbolicTable

def empty : SymbolicTable := ⟨.const 0, .zero, .zero⟩

def singleton (e : SymbolicEntry) : SymbolicTable := ⟨.const 1, e, .zero⟩

def pair (a b : SymbolicEntry) : SymbolicTable := ⟨.const 2, a, b⟩

def active (t : SymbolicTable) (i : Nat) : Formula :=
  .test ⟨.const (i + 1), t.length⟩

def valid (t : SymbolicTable) : Formula :=
  let empty := Formula.both (.neg (t.active 0)) (.both (t.first.same .zero) (t.second.same .zero))
  let single := Formula.both (.neg (t.active 1)) (t.second.same .zero)
  let pair := Formula.both (t.active 1) (.both t.second.inRange (.neg (t.second.key.le t.first.key)))
  .both (.test ⟨t.length, .const 2⟩)
    (.either empty (.both (t.active 0) (.both t.first.inRange (.either single pair))))

def same (a b : SymbolicTable) : Formula :=
  let length := Formula.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)
  let known := if a.length.coeff.isEmpty then some a.length.bias
    else if b.length.coeff.isEmpty then some b.length.bias else none
  let first := a.first.same b.first
  let second := a.second.same b.second
  match known with
  | some 0 => length
  | some 1 => .both length first
  | some _ => .both length (.both first second)
  | none => .both length (.either (.neg (a.active 0))
    (.both first (.either (.neg (a.active 1)) second)))

def hasKeyAt (t : SymbolicTable) (i : Nat) (key : Number) : Formula :=
  .both (t.active i) (key.same (if i == 0 then t.first.key else t.second.key))

end SymbolicTable

inductive Sym where
  | num (n : Number)
  | flag (f : Formula)
  | record (name : String) (fields : List (String × Sym))
  | table (name : String) (contents : SymbolicTable)
  | success (payload : Sym)
  | failure (tag : Nat)
  deriving Inhabited, Lean.ToExpr

-- Decidable string equality and disjoint patterns keep kernel reduction axiom-free.
mutual
def Sym.same : Sym → Sym → Formula
  | .num a, .num b => .both (a.le b) (b.le a)
  | .flag a, .flag b => .either (.both a b) (.both (.neg a) (.neg b))
  | .record a xs, .record b ys => if a = b then sameFields xs ys else .lit false
  | .table a x, .table b y => if a = b then x.same y else .lit false
  | .success a, .success b => a.same b
  | .failure a, .failure b => .lit (a == b)
  | .num _, .flag _ | .num _, .record .. | .num _, .success _ | .num _, .failure _
  | .flag _, .num _ | .flag _, .record .. | .flag _, .success _ | .flag _, .failure _
  | .record .., .num _ | .record .., .flag _ | .record .., .success _ | .record .., .failure _
  | .success _, .num _ | .success _, .flag _ | .success _, .record .. | .success _, .failure _
  | .failure _, .num _ | .failure _, .flag _ | .failure _, .record .. | .failure _, .success _
  | .table .., .num _ | .table .., .flag _ | .table .., .record .. | .table .., .success _
  | .table .., .failure _ | .num _, .table .. | .flag _, .table .. | .record .., .table ..
  | .success _, .table .. | .failure _, .table .. => .lit false

private def sameFields : List (String × Sym) → List (String × Sym) → Formula
  | [], [] => .lit true
  | (k, x) :: xs, (l, y) :: ys =>
    if k = l then .both (x.same y) (sameFields xs ys) else .lit false
  | [], _ :: _ | _ :: _, [] => .lit false
end

-- Outside is reserved for excluded inputs or disallowed candidate outputs.
-- A business error is a normal return, never an excluded path or a fault.
inductive Exit where
  | returned (value : Sym)
  | outside
  | fault (site : Nat)
  deriving Inhabited, Lean.ToExpr

def Exit.accepted : Exit → Bool
  | .returned _ => true
  | .outside | .fault _ => false

def Exit.failed : Exit → Bool
  | .fault _ => true
  | .outside | .returned _ => false

def Exit.different : Exit → Exit → Formula
  | .returned a, .returned b => .neg (a.same b)
  | .outside, _ | .fault _, _ => .lit false
  | .returned _, .outside | .returned _, .fault _ => .lit false

inductive Flow where
  | stop (out : Exit)
  | branch (guard : Formula) (yes no : Flow)
  | restrict (guard : Formula) (inside : Flow)
  deriving Inhabited, Lean.ToExpr

namespace Flow

def run (v : Assignment) : Flow → Exit
  | .stop out => out
  | .branch g y n => if g.eval v then y.run v else n.run v
  | .restrict g y => if g.eval v then y.run v else .outside

-- An excluded assignment contributes no branch when the query ignores it.
private def restricted (g inside outside : Formula) : Formula :=
  let branch := .either (.both g inside) (.both (.neg g) outside)
  match outside with
  | .lit b => if b then branch else .both g inside
  | .test _ | .either .. | .both .. | .neg _ => branch

private theorem evalBranches (v : Assignment) (g y n : Formula) :
    (Formula.either (.both g y) (.both (.neg g) n)).eval v =
      (if g.eval v then y.eval v else n.eval v) := by
  change ((g.eval v && y.eval v) || (!g.eval v && n.eval v)) = _
  cases g.eval v
  · rfl
  · exact Bool.or_false _

private theorem evalRestricted (v : Assignment) (g y n : Formula) :
    (restricted g y n).eval v = (if g.eval v then y.eval v else n.eval v) := by
  cases n with
  | lit b =>
    cases b
    · change (g.eval v && y.eval v) = _
      cases g.eval v <;> rfl
    · exact evalBranches v g y _
  | test _ | either _ _ | both _ _ | neg _ => exact evalBranches v g y _

def query (q : Exit → Formula) : Flow → Formula
  | .stop out => q out
  | .branch g y n => .either (.both g (y.query q)) (.both (.neg g) (n.query q))
  | .restrict g y => restricted g (y.query q) (q .outside)

theorem evalQuery (v : Assignment) (q : Exit → Formula) (t : Flow) :
    (t.query q).eval v = (q (t.run v)).eval v := by
  induction t with
  | stop => rfl
  | branch g y n iy inn =>
    change ((g.eval v && (y.query q).eval v) || (!g.eval v && (n.query q).eval v)) =
      (q (if g.eval v then y.run v else n.run v)).eval v
    rw [iy, inn]
    cases g.eval v
    · rfl
    · exact Bool.or_false _
  | restrict g y iy =>
    change (restricted g (y.query q) (q .outside)).eval v =
      (q (if g.eval v then y.run v else .outside)).eval v
    rw [evalRestricted, iy]
    cases g.eval v <;> rfl

end Flow

-- Fixed denotation of one operation. The two candidates range independently
-- over the declared result type and never evaluate the implementation.
structure Model where
  entry : Flow
  checkedBody : Flow
  left : Flow
  right : Flow
  deriving Inhabited, Lean.ToExpr

namespace Model

def domain (m : Model) : Formula := m.entry.query fun e => .lit e.accepted

def violation (m : Model) : Formula :=
  .either (m.entry.query fun e => .lit e.failed)
    (.both m.domain (m.checkedBody.query fun e => .lit (!e.accepted)))

def undefinedPost (m : Model) : Formula :=
  .both m.domain (m.left.query fun e => .lit e.failed)

def ambiguous (m : Model) : Formula :=
  .both m.domain (m.left.query fun a => m.right.query a.different)

def Correct (m : Model) : Prop :=
  ∀ v, (m.entry.run v).failed = false ∧
    ((m.entry.run v).accepted = true → ∃ out, m.checkedBody.run v = .returned out)

def Defined (m : Model) : Prop :=
  ∀ v, (m.entry.run v).accepted = true → (m.left.run v).failed = false

def Unique (m : Model) : Prop :=
  ∀ v, (m.entry.run v).accepted = true →
    ((m.left.run v).different (m.right.run v)).eval v = false

def InhabitedDomain (m : Model) : Prop := ∃ v, (m.entry.run v).accepted = true

theorem inhabited (m : Model) (v : Assignment) (h : m.domain.eval v = true) :
    m.InhabitedDomain := by
  unfold domain at h
  rw [Flow.evalQuery] at h
  exact ⟨v, h⟩

theorem correct (m : Model) (h : m.violation.Empty) : m.Correct := by
  intro v
  have ok := h v
  unfold violation domain at ok
  change ((_ || (_ && _)) = false) at ok
  rw [Flow.evalQuery, Flow.evalQuery, Flow.evalQuery] at ok
  change ((m.entry.run v).failed || ((m.entry.run v).accepted &&
    !(m.checkedBody.run v).accepted)) = false at ok
  cases bad : (m.entry.run v).failed <;> rw [bad] at ok
  · refine ⟨rfl, ?_⟩
    intro allowed
    rw [allowed] at ok
    cases result : m.checkedBody.run v <;> rw [result] at ok
    · exact ⟨_, rfl⟩
    · contradiction
    · contradiction
  · contradiction

theorem defined (m : Model) (h : m.undefinedPost.Empty) : m.Defined := by
  intro v allowed
  have ok := h v
  unfold undefinedPost domain at ok
  change (_ && _) = false at ok
  rw [Flow.evalQuery, Flow.evalQuery] at ok
  change ((m.entry.run v).accepted && (m.left.run v).failed) = false at ok
  rw [allowed] at ok
  exact ok

theorem unique (m : Model) (h : m.ambiguous.Empty) : m.Unique := by
  intro v allowed
  have ok := h v
  unfold ambiguous domain at ok
  change (_ && _) = false at ok
  rw [Flow.evalQuery, Flow.evalQuery, Flow.evalQuery] at ok
  change ((m.entry.run v).accepted &&
    ((m.left.run v).different (m.right.run v)).eval v) = false at ok
  rw [allowed] at ok
  exact ok

/- `Strict` alone does not exclude a fault of the second candidate, `right`: `Defined`
speaks of `left`. It is excluded in practice because `describe` (`Semantics.lean`)
builds `left` and `right` the same way. -/
def Strict (m : Model) : Prop :=
  m.InhabitedDomain ∧ m.Correct ∧ m.Defined ∧ m.Unique

theorem strict (m : Model) (dom : m.InhabitedDomain) (body : m.Correct)
    (definedPost : m.Defined) (one : m.Unique) : m.Strict :=
  ⟨dom, body, definedPost, one⟩

end Model
end Pendula.Proof
