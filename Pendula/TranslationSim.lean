import Pendula.TranslationFuel
import Pendula.TranslationLemmas
import Pendula.TranslationTyped

/-!
The first part of `Faithful` (issue #170), by induction on the depth of the translation:
on an assignment, the flow of an expression returns what the evaluator returns, or faults
where the evaluator stops. This file holds the statement of the induction and what the
cases share; `TranslationSimple.lean` holds the cases that read no declaration and no operator.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

/-! ### What the evaluator does, whatever the fuel above its cost

The depth never matters: it is at least the fuel. -/

def Gives {α : Type} (a : Nat → EvalM α) (value : α) : Prop :=
  ∃ cost, ∀ depth fuel, fuel ≤ depth → cost ≤ fuel → (a depth).run fuel = .ok (value, fuel - cost)

def Fails {α : Type} (a : Nat → EvalM α) (P : Issue → Prop) : Prop :=
  ∃ cost, ∀ depth fuel, fuel ≤ depth → cost ≤ fuel → ∃ e, (a depth).run fuel = .error e ∧ P e

namespace Gives

variable {α β : Type}

theorem pure (value : α) : Gives (fun _ => Pure.pure value) value :=
  ⟨0, fun _ _ _ _ => rfl⟩

theorem visit (t : Token) : Gives (fun _ => Pendula.Front.visit t) () := by
  refine ⟨1, fun _ fuel _ enough => ?_⟩
  have some : ¬ fuel < 1 := by omega
  simp only [visit_run, some, ite_false]

theorem bind {a : Nat → EvalM α} {f : Nat → α → EvalM β} {x : α} {y : β} (first : Gives a x)
    (rest : Gives (fun d => f d x) y) : Gives (fun d => a d >>= f d) y := by
  obtain ⟨m, first⟩ := first
  obtain ⟨n, rest⟩ := rest
  refine ⟨m + n, fun depth fuel deep enough => ?_⟩
  have one := first depth fuel deep (by omega)
  have two := rest depth (fuel - m) (by omega) (by omega)
  rw [Nat.sub_sub] at two
  show (a depth).run fuel >>= (fun p => (f depth p.1).run p.2) = _
  rw [one]
  exact two

theorem fails {a : Nat → EvalM α} {f : Nat → α → EvalM β} {x : α} {P : Issue → Prop}
    (first : Gives a x) (rest : Fails (fun d => f d x) P) : Fails (fun d => a d >>= f d) P := by
  obtain ⟨m, first⟩ := first
  obtain ⟨n, rest⟩ := rest
  refine ⟨m + n, fun depth fuel deep enough => ?_⟩
  have one := first depth fuel deep (by omega)
  obtain ⟨e, two, holds⟩ := rest depth (fuel - m) (by omega) (by omega)
  refine ⟨e, ?_, holds⟩
  show (a depth).run fuel >>= (fun p => (f depth p.1).run p.2) = _
  rw [one]
  exact two

end Gives

theorem Fails.bind {α β : Type} {a : Nat → EvalM α} {f : Nat → α → EvalM β} {P : Issue → Prop}
    (first : Fails a P) : Fails (fun d => a d >>= f d) P := by
  obtain ⟨m, first⟩ := first
  refine ⟨m, fun depth fuel deep enough => ?_⟩
  obtain ⟨e, one, holds⟩ := first depth fuel deep enough
  refine ⟨e, ?_, holds⟩
  show (a depth).run fuel >>= (fun p => (f depth p.1).run p.2) = _
  rw [one]
  rfl

/-! ### The statement of the induction -/

/-- The faults of the translation: a clause holds no call, so there only an overflow faults. -/
def Faults (calls : Bool) (e : Issue) : Prop :=
  e.tag ≠ "EVAL_LIMIT" ∧ (calls = false → e.tag = "OVERFLOW")

/-- `value` is of type `ty`. A mathematical integer is of no declared type. -/
def Of (ty : Ty) (value : Value) : Prop :=
  (ty = .math ∧ ∃ n, value = .num n) ∨ (evaluator_private% valueMatches) ty value = true

mutual
/-- What `Denotes` leaves open and equality needs: no table of `x` has more entries than its two
places, and an error of `x` is the first with its reason. -/
def Short (v : Assignment) : Ty → Sym → Prop
  | _, .table _ contents => contents.length.eval v ≤ 2
  | ty, .record _ syms =>
    match ty with
    | .record _ fields => ShortFields v fields syms
    | _ => True
  | ty, .success x =>
    match ty with
    | .outcome payload _ => Short v payload x
    | _ => True
  | ty, .failure index =>
    match ty with
    | .outcome _ reasons => ∀ j < index, reasons[j]? ≠ reasons[index]?
    | _ => True
  | _, _ => True

def ShortFields (v : Assignment) : List (String × Ty) → List (String × Sym) → Prop
  | (_, ty) :: fields, (_, x) :: rest => Short v ty x ∧ ShortFields v fields rest
  | _, _ => True
end

/-- `x` stands for `value`, of type `ty`. -/
structure Stands (v : Assignment) (ty : Ty) (x : Sym) (value : Value) : Prop where
  denotes : Denotes v ty x value
  typed : Of ty value
  short : Short v ty x

/-- The evaluator `a` does what the exit of the model says, for an expression of type `ty`. -/
def Sim (v : Assignment) (calls : Bool) (ty : Ty) (exit : Exit) (a : Nat → EvalM Value) : Prop :=
  match exit with
  | .returned x => ∃ value, Gives a value ∧ Stands v ty x value
  | .fault _ => Fails a (Faults calls)
  | .outside => False

/-- The names of the translation stand for those of the evaluator, each of its type. -/
inductive Env (v : Assignment) :
    List (String × Ty) → List (String × Sym) → Values → Prop
  | nil : Env v [] [] []
  | cons {name ty x value env syms values} : Stands v ty x value → Env v env syms values →
      Env v ((name, ty) :: env) ((name, x) :: syms) ((name, value) :: values)

def Constants (v : Assignment) (program : Program) (syms : List (String × Sym))
    (values : Values) : Prop :=
  ∀ name d, program.find? (·.name.text == name) = some d → d.constant = true →
    ∃ x value, syms.lookup name = some x ∧ values.lookup name = some value ∧
      Stands v d.output x value ∧ (evaluator_private% valueMatches) d.output value = true

/-- A call finds in `program` the declaration that the reader typed it against. `program` is
that of the translation, or of the evaluator. -/
def Linked (declared program : Program) : Prop :=
  ∀ name d, declared.find? (·.name.text == name) = some d →
    program.find? (·.name.text == name) = some d

/-- The translation to depth `depth` does what the evaluator does. -/
def Simulates (v : Assignment) (rt : Runtime) (s : Signature) (depth : Nat) : Prop :=
  ∀ (ctx : semantics% Context) (locals : List (String × Ty)) (values : Values) (expr : K)
    (w w' : semantics% Work) (out : Flow),
    Typed s locals expr → Env v locals ((semantics% Context.locals) ctx) values →
    Constants v s.program ((semantics% Context.constants) ctx) rt.constants →
    Linked s.program ((semantics% Context.program) ctx) → Linked s.program rt.program →
    (semantics% evaluate) depth ctx expr w = .ok (out, w') →
    Sim v s.calls expr.ty (out.run v) (fun d => evaluate rt d values expr)

theorem Env.found {v : Assignment} {env : List (String × Ty)} {syms : List (String × Sym)}
    {values : Values} (same : Env v env syms values) (name : String) :
    (env.lookup name = none ∧ syms.lookup name = none ∧ values.lookup name = none) ∨
      ∃ ty x value, env.lookup name = some ty ∧ syms.lookup name = some x ∧
        values.lookup name = some value ∧ Stands v ty x value := by
  induction same with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | @cons key ty x value env syms values stands _ ih =>
    simp only [List.lookup_cons]
    cases name == key
    · exact ih
    · exact .inr ⟨ty, x, value, rfl, rfl, rfl, stands⟩

/-- Sequencing, as `next_run` states it, against a `bind` of the evaluator. -/
theorem Sim.seq {v : Assignment} {calls : Bool} {ty result : Ty} {t out : Flow}
    {a : Nat → EvalM Value} {g : Nat → Value → EvalM Value}
    {k : Sym → StateT (semantics% Work) (Except String) Flow}
    (first : Sim v calls ty (t.run v) a)
    (turned : (∃ x m m' u, t.run v = .returned x ∧ k x m = .ok (u, m') ∧ out.run v = u.run v) ∨
      ((∀ x, t.run v ≠ .returned x) ∧ out.run v = t.run v))
    (rest : ∀ x value m m' u, Stands v ty x value → k x m = .ok (u, m') →
      Sim v calls result (u.run v) (fun d => g d value)) :
    Sim v calls result (out.run v) (fun d => a d >>= g d) := by
  rcases turned with ⟨x, m, m', u, returns, ran, same⟩ | ⟨other, same⟩
  · rw [returns] at first
    obtain ⟨value, gives, stands⟩ := first
    have after := rest x value m m' u stands ran
    rw [same]
    cases exit : u.run v with
    | returned y =>
      rw [exit] at after
      obtain ⟨final, last, stands⟩ := after
      exact ⟨final, gives.bind last, stands⟩
    | fault site => rw [exit] at after; exact gives.fails after
    | outside => rw [exit] at after; exact after.elim
  · rw [same]
    cases exit : t.run v with
    | returned x => exact (other x exit).elim
    | fault site => rw [exit] at first; exact first.bind
    | outside => rw [exit] at first; exact first.elim

theorem Sim.visit {v : Assignment} {calls : Bool} {ty : Ty} {exit : Exit} {t : Token}
    {a : Nat → EvalM Value} (h : Sim v calls ty exit a) :
    Sim v calls ty exit (fun d => Pendula.Front.visit t >>= fun _ => a d) := by
  cases exit with
  | returned x =>
    obtain ⟨value, gives, stands⟩ := h
    exact ⟨value, (Gives.visit t).bind gives, stands⟩
  | fault site => exact (Gives.visit t).fails h
  | outside => exact h

theorem started {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {w w' : σ} {y : β} (h : (a >>= f) w = .ok (y, w')) :
    ∃ x m, a w = .ok (x, m) ∧ f x m = .ok (y, w') := by
  change (a w >>= fun p => f p.1 p.2) = _ at h
  cases r : a w with
  | error e => rw [r] at h; cases h
  | ok p => rw [r] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem truth_of_bool {value : Value} (h : Of .bool value) : ∃ b, value = .truth b := by
  rcases h with ⟨h, _⟩ | h
  · cases h
  · cases value <;> first | exact ⟨_, rfl⟩ | cases h

theorem num_of_number {ty : Ty} {value : Value} (numeric : ty = .i32 ∨ ty = .math)
    (h : Of ty value) : ∃ n, value = .num n := by
  rcases h with ⟨_, h⟩ | h
  · exact h
  · rcases numeric with rfl | rfl <;> cases value <;> first | exact ⟨_, rfl⟩ | cases h

theorem num_of_flag {v : Assignment} {ty : Ty} {x : Sym} {n : Int}
    (h : Denotes v ty x (.num n)) : ∃ a, x = .num a ∧ n = a.value v := by
  cases x <;> simp only [Denotes] at h
  exact ⟨_, rfl, h⟩

theorem flag_of_truth {v : Assignment} {ty : Ty} {x : Sym} {b : Bool}
    (h : Denotes v ty x (.truth b)) : ∃ f, x = .flag f ∧ b = f.eval v := by
  cases x <;> simp only [Denotes] at h
  exact ⟨_, rfl, h⟩

end Pendula.Proof
