import Pendula.TranslationEquality

/-!
The cases of the induction (`Simulates`) for the binary operators.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

private theorem constant {α : Type} {a : EvalM α} {value : α}
    (ran : ∀ fuel, a.run fuel = .ok (value, fuel)) : Gives (fun _ => a) value :=
  ⟨0, fun _ fuel _ _ => by simpa using ran fuel⟩

/-- A sum or a difference of `I32` that the evaluator returns is one. -/
private theorem in_range {t : Token} {op : String} (known : op = "+" ∨ op = "-") {x y n : Int}
    (ran : (binary t .i32 op (.num x) (.num y)).run 0 = .ok (.num n, 0)) : fitsI32 n = true := by
  have kept : ∀ (m : Int) (detail : String),
      ((if Ty.i32.isI32 && !fitsI32 m then throw (t.issue "OVERFLOW" detail)
        else Pure.pure (Value.num m) : EvalM Value).run 0) = .ok (.num n, 0) →
      fitsI32 n = true := by
    intro m detail h
    cases fits : fitsI32 m <;> rw [fits] at h
    · cases h
    · cases h; exact fits
  rcases known with rfl | rfl <;> exact kept _ _ ran

section

variable {v : Assignment} {t : Token} {ctx : semantics% Context}
  {w w' : semantics% Work} {out : Flow}

theorem equality_sim_of {calls : Bool} {ty result : Ty} {op : String}
    (known : op = "=" ∨ op = "!=") {x y : Sym} {left right : Value}
    (xs : Stands v ty x left) (ys : Stands v ty y right)
    (h : (semantics% binary) ctx t result op x y w = .ok (out, w')) :
    Sim v calls .bool (out.run v) (fun _ => binary t result op left right) := by
  have same : (x.same y).eval v = (left == right) := by
    rw [Bool.eq_iff_iff, beq_iff_eq]
    exact same_eval v x ty y left right xs.denotes ys.denotes xs.short ys.short
  have exit : out.run v = .returned (.flag (if op = "=" then x.same y else .neg (x.same y))) := by
    rw [(semantics_unfolded% binary)] at h
    cases tables : ((semantics% hasTable) x || (semantics% hasTable) y) <;>
      rcases known with rfl | rfl <;> dsimp only at h <;> rw [tables] at h
    all_goals first
      | (cases h; rfl)
      | (obtain ⟨_, _, _, h⟩ := started h; cases h; rfl)
  rw [exit]
  have found : ∀ b : Bool, Gives (fun _ => equalValues t left right >>= fun r =>
      Pure.pure (Value.truth (if b then r else !r)))
      (.truth (if b then left == right else !(left == right))) :=
    fun b => Gives.bind (equal_gives t left right) (Gives.pure _)
  rcases known with rfl | rfl
  · refine ⟨.truth (left == right), found true, ?_, .inr rfl, trivial⟩
    simp only [Denotes, ite_true, same]
  · refine ⟨.truth (!(left == right)), found false, ?_, .inr rfl, trivial⟩
    rw [ite_eq_right (by decide)]
    simp only [Denotes, Formula.eval, same]

theorem boolean_sim_of {calls : Bool} {ty : Ty} {op : String} (known : op = "and" ∨ op = "or")
    {x y : Sym} {left right : Value} (xs : Denotes v .bool x left) (ys : Denotes v .bool y right)
    (xf : Of .bool left) (yf : Of .bool right)
    (h : (semantics% binary) ctx t .bool op x y w = .ok (out, w')) (result : ty = .bool) :
    Sim v calls ty (out.run v) (fun _ => binary t .bool op left right) := by
  obtain ⟨a, rfl⟩ := truth_of_bool xf
  obtain ⟨b, rfl⟩ := truth_of_bool yf
  obtain ⟨f, rfl, rfl⟩ := flag_of_truth xs
  obtain ⟨g, rfl, rfl⟩ := flag_of_truth ys
  obtain ⟨r, exit, _⟩ := boolean_run v ctx t .bool op known f g w w' out 0 h
  rw [exit, result]
  refine ⟨.truth (r.eval v), constant fun fuel => ?_, by simp only [Denotes], .inr rfl, trivial⟩
  obtain ⟨r', exit', ran⟩ := boolean_run v ctx t .bool op known f g w w' out fuel h
  rw [exit] at exit'
  cases exit'
  exact ran

theorem comparison_sim_of {calls : Bool} {ty : Ty} (numeric : ty = .i32 ∨ ty = .math)
    {op : String} (known : op ∈ ["<=", ">=", "<", ">"]) {x y : Sym} {left right : Value}
    (xs : Denotes v ty x left) (ys : Denotes v ty y right) (xf : Of ty left) (yf : Of ty right)
    (h : (semantics% binary) ctx t .bool op x y w = .ok (out, w')) :
    Sim v calls .bool (out.run v) (fun _ => binary t .bool op left right) := by
  obtain ⟨a, rfl⟩ := num_of_number numeric xf
  obtain ⟨b, rfl⟩ := num_of_number numeric yf
  obtain ⟨f, rfl, rfl⟩ := num_of_flag xs
  obtain ⟨g, rfl, rfl⟩ := num_of_flag ys
  obtain ⟨r, exit, _⟩ := comparison_run v ctx t .bool op known f g w w' out 0 h
  rw [exit]
  refine ⟨.truth (r.eval v), constant fun fuel => ?_, by simp only [Denotes], .inr rfl, trivial⟩
  obtain ⟨r', exit', ran⟩ := comparison_run v ctx t .bool op known f g w w' out fuel h
  rw [exit] at exit'
  cases exit'
  exact ran

theorem arithmetic_sim_of {calls : Bool} {ty : Ty} (numeric : ty = .i32 ∨ ty = .math)
    {op : String} (known : op = "+" ∨ op = "-") {x y : Sym} {left right : Value}
    (xs : Denotes v ty x left) (ys : Denotes v ty y right) (xf : Of ty left) (yf : Of ty right)
    (h : (semantics% binary) ctx t ty op x y w = .ok (out, w')) :
    Sim v calls ty (out.run v) (fun _ => binary t ty op left right) := by
  obtain ⟨a, rfl⟩ := num_of_number numeric xf
  obtain ⟨b, rfl⟩ := num_of_number numeric yf
  obtain ⟨f, rfl, rfl⟩ := num_of_flag xs
  obtain ⟨g, rfl, rfl⟩ := num_of_flag ys
  rcases arithmetic_run v ctx t ty numeric op known f g w w' out 0 h with
    ⟨r, exit, ran⟩ | ⟨site, e, exit, _, _⟩
  · rw [exit]
    refine ⟨.num (r.value v), constant fun fuel => ?_, by simp only [Denotes], ?_, by simp [Short]⟩
    · rcases arithmetic_run v ctx t ty numeric op known f g w w' out fuel h with
        ⟨r', exit', ran'⟩ | ⟨_, _, exit', _⟩
      · rw [exit] at exit'; cases exit'; exact ran'
      · rw [exit] at exit'; cases exit'
    · rcases numeric with rfl | rfl
      · exact .inr (in_range known ran)
      · exact .inl ⟨rfl, _, rfl⟩
  · rw [exit]
    refine ⟨0, fun _ fuel _ _ => ?_⟩
    rcases arithmetic_run v ctx t ty numeric op known f g w w' out fuel h with
      ⟨_, exit', _⟩ | ⟨_, e', _, ran, overflow⟩
    · rw [exit] at exit'; cases exit'
    · exact ⟨e', ran, by rw [overflow]; decide, fun _ => overflow⟩

end

section

variable {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
  {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token} {ty : Ty}
  {w w' : semantics% Work} {out : Flow}

/-- Every operator but `implies`: both operands, then the operator. -/
theorem binary_sim (ih : Simulates v rt s depth) (op : String)
    (known : op ∈ ["+", "-", "<", ">", "<=", ">=", "and", "or", "=", "!="]) (a b : K)
    (typed : Typed s locals (.node t ty (.binary op) [a, b]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.binary op) [a, b]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.binary op) [a, b])) := by
  have other : op ≠ "implies" := by
    rintro rfl
    simp at known
  have turned : ∃ m first m1,
      (semantics% evaluate) depth ctx a m = .ok (first, m1) ∧
      (semantics% next) first (fun x => (semantics% evaluate) depth ctx b >>= fun second =>
        (semantics% next) second (fun y => (semantics% binary) ctx t ty op x y)) m1 =
          .ok (out, w') := by
    rw [(semantics_unfolded% evaluate)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h <;>
      (obtain ⟨_, m, _, h⟩ := started h
       obtain ⟨first, m1, ran, h⟩ := started h
       exact ⟨m, first, m1, ran, h⟩)
  obtain ⟨m, first, m1, ranA, h⟩ := turned
  cases typed with
  | node shape _ children =>
    obtain ⟨same, shape⟩ := shape
    have one : Typed s locals a := children (a, 0) (by simp)
    have two : Typed s locals b := children (b, 1) (by simp)
    have simA := ih _ _ _ _ _ _ _ one names constants translated evaluated ranA
    have shortcut : (op == "implies") = false := beq_eq_false_iff_ne.mpr other
    simp only [evaluate.eq_def rt _ values (.node t ty (.binary op) [a, b]), shortcut,
      Bool.false_and, Bool.false_eq_true, ite_false]
    refine Sim.visit (Sim.seq simA (next_run v _ first _ _ _ h)
      fun x left n n' u xStands ran => ?_)
    obtain ⟨second, m2, ranB, ran⟩ := started ran
    have simB := ih _ _ _ _ _ _ _ two names constants translated evaluated ranB
    rw [← same] at simB
    refine Sim.seq (g := fun _ right => binary t ty op left right) simB
      (next_run v _ second _ _ _ ran) fun y right k k' z yStands done => ?_
    have xs := xStands.denotes
    have xf := xStands.typed
    have ys := yStands.denotes
    have yf := yStands.typed
    rcases shape with ⟨sign, numeric, rfl⟩ | ⟨order, numeric, rfl⟩ | ⟨equal, _⟩ |
      ⟨logic, boolean, rfl⟩
    · exact arithmetic_sim_of numeric (by simpa using sign) xs ys xf yf done
    · exact comparison_sim_of numeric (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at order ⊢
        rcases order with h | h | h | h <;> simp [h]) xs ys xf yf done
    · rename_i result
      subst result
      exact equality_sim_of (by simpa using equal) xStands yStands done
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at logic
      rw [boolean] at xs ys xf yf
      rcases logic with rfl | rfl | rfl
      · exact boolean_sim_of (.inl rfl) xs ys xf yf done rfl
      · exact boolean_sim_of (.inr rfl) xs ys xf yf done rfl
      · exact absurd rfl other

theorem implies_sim (ih : Simulates v rt s depth) (a b : K)
    (typed : Typed s locals (.node t ty (.binary "implies") [a, b]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.binary "implies") [a, b]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.binary "implies") [a, b])) := by
  rw [(semantics_unfolded% evaluate)] at h
  dsimp only at h
  obtain ⟨_, m, _, h⟩ := started h
  obtain ⟨first, m1, ranA, h⟩ := started h
  change (semantics% next) first (fun x => do
    let .flag g := x | throw (t.message "READER_TYPE" "implies")
    return .branch g (← (semantics% evaluate) depth ctx b) (.stop (.returned (.flag (.lit true))))) m1 =
      .ok (out, w') at h
  have turned := h
  clear h
  cases typed with
  | node shape _ children =>
    obtain ⟨same, shape⟩ := shape
    have typing : a.ty = .bool ∧ ty = .bool := by
      rcases shape with ⟨sign, _⟩ | ⟨order, _⟩ | ⟨equal, _⟩ | ⟨_, boolean, result⟩
      · simp at sign
      · simp at order
      · simp at equal
      · exact ⟨boolean, result⟩
    obtain ⟨boolean, rfl⟩ := typing
    have one : Typed s locals a := children (a, 0) (by simp)
    have two : Typed s locals b := children (b, 1) (by simp)
    have simA := ih _ _ _ _ _ _ _ one names constants translated evaluated ranA
    rw [boolean] at simA
    simp only [evaluate.eq_def rt _ values (.node t .bool (.binary "implies") [a, b])]
    refine Sim.visit (Sim.seq simA (next_run v _ first _ _ _ turned) fun x left _ _ u ⟨xs, xf, _⟩ ran => ?_)
    obtain ⟨p, rfl⟩ := truth_of_bool xf
    obtain ⟨guard, rfl, rfl⟩ := flag_of_truth xs
    obtain ⟨second, _, ranB, ran⟩ := started ran
    cases ran
    have simB := ih _ _ _ _ _ _ _ two names constants translated evaluated ranB
    rw [← same, boolean] at simB
    cases c : guard.eval v <;> simp only [Flow.run, c, ite_true, Bool.false_eq_true, ite_false]
    · exact ⟨.truth true, Gives.pure _, by simp only [Denotes, Formula.eval], .inr rfl, trivial⟩
    · change Sim v s.calls .bool (second.run v) (fun d => evaluate rt d values b >>= fun right =>
        binary t .bool "implies" (.truth true) right)
      cases exit : second.run v with
      | returned y =>
        rw [exit] at simB
        obtain ⟨right, gives, ys, yf, short⟩ := simB
        obtain ⟨q, rfl⟩ := truth_of_bool yf
        exact ⟨.truth q, gives.bind (constant fun _ => rfl), ys, yf, short⟩
      | fault site => rw [exit] at simB; exact simB.bind
      | outside => rw [exit] at simB; exact simB.elim

end

end Pendula.Proof
