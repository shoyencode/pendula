import Pendula.TranslationSim

/-!
The cases of the induction (`Simulates`) that read no declaration and no operator.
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

theorem found_field (v : Assignment) (name : String) (x : Sym) :
    ∀ (fields : List (String × Ty)) (syms : List (String × Sym)) (values : Values) (ty : Ty),
      DenotesFields v fields syms values →
      (evaluator_private% fieldsMatch) fields values = true →
      fields.lookup name = some ty → syms.lookup name = some x → ShortFields v fields syms →
      ∃ value, values.lookup name = some value ∧ Denotes v ty x value ∧ Short v ty x ∧
        (evaluator_private% valueMatches) ty value = true := by
  intro fields syms
  induction syms generalizing fields with
  | nil => intro _ _ _ _ _ found _; cases found
  | cons head rest ih =>
    intro values ty stands fits typed found short
    obtain ⟨key, y⟩ := head
    rcases values with _ | ⟨⟨label, value⟩, values⟩
    · simp [DenotesFields] at stands
    · rcases fields with _ | ⟨⟨declared, t⟩, fields⟩
      · simp [DenotesFields] at stands
      · simp only [DenotesFields] at stands
        obtain ⟨rfl, here, there⟩ := stands
        have parts : (declared == key && (evaluator_private% valueMatches) t value &&
            (evaluator_private% fieldsMatch) fields values) = true := fits
        simp only [Bool.and_eq_true, beq_iff_eq] at parts
        obtain ⟨⟨rfl, matched⟩, others⟩ := parts
        simp only [List.lookup_cons] at typed found ⊢
        cases same : name == declared <;> simp only [same] at typed found ⊢
        · exact ih fields values ty there others typed found short.2
        · cases typed; cases found
          exact ⟨value, rfl, here, short.1, matched⟩

/-! ### The cases -/

section Cases

variable {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
  {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token} {ty : Ty}
  {w w' : semantics% Work} {out : Flow}

theorem number_sim (n : Int) (typed : Typed s locals (.node t ty (.number n) []))
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.number n) []) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty (.number n) [])) := by
  cases typed with
  | node shape _ _ =>
    obtain ⟨fits, rfl⟩ := shape
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    cases h
    simp only [evaluate.eq_def rt _ values (.node t .i32 (.number n) [])]
    refine Sim.visit ⟨.num n, Gives.pure _, ?_, .inr fits, trivial⟩
    simp only [Denotes, Number.value_const]

theorem boolean_sim (b : Bool) (typed : Typed s locals (.node t ty (.boolean b) []))
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.boolean b) []) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty (.boolean b) [])) := by
  cases typed with
  | node shape _ _ =>
    obtain rfl : ty = .bool := shape
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    cases h
    simp only [evaluate.eq_def rt _ values (.node t .bool (.boolean b) [])]
    refine Sim.visit ⟨.truth b, Gives.pure _, ?_, .inr rfl, trivial⟩
    simp only [Denotes, Formula.eval]

theorem ref_sim (name : String) (typed : Typed s locals (.node t ty (.ref name) []))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.ref name) []) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty (.ref name) [])) := by
  cases typed with
  | node shape _ _ =>
    have bound : ∃ x value,
        (((semantics% Context.locals) ctx).lookup name <|>
          ((semantics% Context.constants) ctx).lookup name) = some x ∧
        (values.lookup name <|> rt.constants.lookup name) = some value ∧
        Stands v ty x value := by
      rcases names.found name with ⟨no, sym, val⟩ | ⟨ty', x, value, yes, sym, val, stands⟩
      · rcases shape with local_ | ⟨_, d, found, constant, rfl⟩
        · rw [no] at local_; cases local_
        · obtain ⟨x, value, one, two, stands, _⟩ := constants name d found constant
          exact ⟨x, value, by rw [sym]; exact one, by rw [val]; exact two, stands⟩
      · rcases shape with local_ | ⟨none_, _⟩
        · rw [yes] at local_
          cases local_
          exact ⟨x, value, by rw [sym]; rfl, by rw [val]; rfl, stands⟩
        · rw [yes] at none_; cases none_
    obtain ⟨x, value, one, two, stands⟩ := bound
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    rw [one] at h
    cases h
    simp only [evaluate.eq_def rt _ values (.node t ty (.ref name) []), two]
    exact Sim.visit ⟨value, Gives.pure _, stands⟩

theorem negate_sim (ih : Simulates v rt s depth) (a : K)
    (typed : Typed s locals (.node t ty .negate [a]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .negate [a]) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty .negate [a])) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨bool, rfl⟩ := shape
    have child : Typed s locals a := children (a, 0) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', first, h⟩ := started h
    have one := ih _ _ _ _ _ _ _ child names constants translated evaluated first
    rw [bool] at one
    simp only [evaluate.eq_def rt _ values (.node t .bool .negate [a])]
    refine Sim.visit (Sim.seq one (next_run v _ inner _ _ _ h) fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    obtain ⟨b, rfl⟩ := truth_of_bool fits
    obtain ⟨f, rfl, rfl⟩ := flag_of_truth stands
    cases ran
    exact ⟨.truth (!f.eval v), Gives.pure _, by simp only [Denotes, Formula.eval], .inr rfl, trivial⟩

theorem widen_sim (ih : Simulates v rt s depth) (a : K)
    (typed : Typed s locals (.node t ty .widen [a]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .widen [a]) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty .widen [a])) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨small, rfl⟩ := shape
    have child : Typed s locals a := children (a, 0) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    have one := ih _ _ _ _ _ _ _ child names constants translated evaluated h
    rw [small] at one
    simp only [evaluate.eq_def rt _ values (.node t .math .widen [a])]
    refine Sim.visit ?_
    cases exit : out.run v with
    | returned x =>
      rw [exit] at one
      obtain ⟨value, gives, stands, fits, _⟩ := one
      obtain ⟨n, rfl⟩ := num_of_number (.inl rfl) fits
      obtain ⟨num, rfl, same⟩ := num_of_flag stands
      exact ⟨.num n, gives, by simpa only [Denotes] using same, .inl ⟨rfl, n, rfl⟩, trivial⟩
    | fault site => rw [exit] at one; exact one
    | outside => rw [exit] at one; exact one.elim

theorem bind_sim (ih : Simulates v rt s depth) (name : String) (first body : K)
    (typed : Typed s locals (.node t ty (.bind name) [first, body]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.bind name) [first, body]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.bind name) [first, body])) := by
  cases typed with
  | node shape _ children =>
    obtain rfl : body.ty = ty := shape
    have one : Typed s locals first := children (first, 0) (by simp)
    have two : Typed s ((name, first.ty) :: locals) body := children (body, 1) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', ran, h⟩ := started h
    have sim := ih _ _ _ _ _ _ _ one names constants translated evaluated ran
    simp only [evaluate.eq_def rt _ values (.node t body.ty (.bind name) [first, body])]
    refine Sim.visit (Sim.seq sim (next_run v _ inner _ _ _ h) fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    exact ih _ _ _ _ _ _ _ two (by exact .cons ⟨stands, fits, short⟩ names) (by exact constants) (by exact translated) evaluated ran

theorem branch_sim (ih : Simulates v rt s depth) (guard yes no : K)
    (typed : Typed s locals (.node t ty .branch [guard, yes, no]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .branch [guard, yes, no]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty .branch [guard, yes, no])) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨bool, same, other⟩ := shape
    have one : Typed s locals guard := children (guard, 0) (by simp)
    have two : Typed s locals yes := children (yes, 1) (by simp)
    have three : Typed s locals no := children (no, 2) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', ran, h⟩ := started h
    have sim := ih _ _ _ _ _ _ _ one names constants translated evaluated ran
    rw [bool] at sim
    simp only [evaluate.eq_def rt _ values (.node t ty .branch [guard, yes, no])]
    refine Sim.visit (Sim.seq sim (next_run v _ inner _ _ _ h) fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    obtain ⟨b, rfl⟩ := truth_of_bool fits
    obtain ⟨f, rfl, rfl⟩ := flag_of_truth stands
    obtain ⟨left, _, first, ran⟩ := started ran
    obtain ⟨right, _, second, ran⟩ := started ran
    cases ran
    have l := ih _ _ _ _ _ _ _ two names constants translated evaluated first
    have r := ih _ _ _ _ _ _ _ three names constants translated evaluated second
    rw [same] at l
    rw [other] at r
    cases c : f.eval v <;> simp only [Flow.run, c, ite_true, Bool.false_eq_true, ite_false]
    · exact r
    · exact l

theorem field_sim (ih : Simulates v rt s depth) (name : String) (a : K)
    (typed : Typed s locals (.node t ty (.field name) [a]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.field name) [a]) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty (.field name) [a])) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨record, layout, kind, declared⟩ := shape
    have child : Typed s locals a := children (a, 0) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', ran, h⟩ := started h
    have sim := ih _ _ _ _ _ _ _ child names constants translated evaluated ran
    rw [kind] at sim
    simp only [evaluate.eq_def rt _ values (.node t ty (.field name) [a])]
    refine Sim.visit (Sim.seq sim (next_run v _ inner _ _ _ h) fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    rcases fits with ⟨math, _⟩ | fits
    · cases math
    cases value with
    | record actual parts =>
      obtain ⟨n, syms, rfl⟩ : ∃ n syms, x = .record n syms := by
        cases x <;> simp only [Denotes] at stands
        exact ⟨_, _, rfl⟩
      simp only [Denotes] at stands
      obtain ⟨_, stands⟩ := stands
      have matched : (record == actual && (evaluator_private% fieldsMatch) layout parts) = true := fits
      simp only [Bool.and_eq_true] at matched
      dsimp only at ran
      cases found : syms.lookup name with
      | none => rw [found] at ran; cases ran
      | some y =>
        rw [found] at ran
        cases ran
        obtain ⟨final, here, same, shortened, right⟩ :=
          found_field v name y layout syms parts ty stands matched.2 declared found short
        refine ⟨final, ?_, same, .inr right, shortened⟩
        simp only [here]
        exact Gives.pure _
    | _ => cases fits

theorem success_sim (ih : Simulates v rt s depth) (a : K)
    (declared : ∀ payload errors, s.output = .outcome payload errors → payload ≠ .math)
    (typed : Typed s locals (.node t ty .success [a]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .success [a]) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty .success [a])) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨payload, errors, rfl, output, same⟩ := shape
    have child : Typed s locals a := children (a, 0) (by simp)
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', ran, h⟩ := started h
    have sim := ih _ _ _ _ _ _ _ child names constants translated evaluated ran
    rw [same] at sim
    simp only [evaluate.eq_def rt _ values (.node t (.outcome payload errors) .success [a])]
    refine Sim.visit (Sim.seq sim (next_run v _ inner _ _ _ h) fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    cases ran
    refine ⟨.success value, Gives.pure _, by simpa only [Denotes] using stands, .inr ?_, short⟩
    rcases fits with ⟨math, _⟩ | fits
    · exact (declared _ _ output.symm math).elim
    · exact fits

theorem failure_sim (reason : String) (typed : Typed s locals (.node t ty (.failure reason) []))
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.failure reason) []) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.failure reason) [])) := by
  cases typed with
  | node shape _ _ =>
    obtain ⟨payload, errors, rfl, _, member⟩ := shape
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    cases found : errors.findIdx? (· == reason) with
    | none => rw [found] at h; cases h
    | some index =>
      rw [found] at h
      cases h
      simp only [evaluate.eq_def rt _ values (.node t (.outcome payload errors) (.failure reason) [])]
      refine Sim.visit ⟨.failure reason, Gives.pure _, ?_, .inr ?_, ?_⟩
      · obtain ⟨bounds, here, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        simp only [Denotes, List.getElem?_eq_getElem bounds, Option.some.injEq]
        exact eq_of_beq here
      · exact List.contains_iff_mem.mpr member
      · obtain ⟨bounds, here, first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        intro j before same
        have within : j < errors.length := Nat.lt_trans before bounds
        rw [List.getElem?_eq_getElem within, List.getElem?_eq_getElem bounds,
          Option.some.injEq] at same
        exact first j before (by rw [same]; exact here)

end Cases

end Pendula.Proof
