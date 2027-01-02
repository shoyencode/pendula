import Pendula.TranslationArguments

/-!
The induction (`Simulates`) over a list of clauses of a called function: the branches of the
translation do what `checkClauses` does.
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

/-! ### What the evaluator does around an expression -/

/-- A handler changes nothing when the expression gives a value. -/
theorem Gives.caught {α : Type} {a : Nat → EvalM α} {x : α} (h : Nat → Issue → EvalM α)
    (first : Gives a x) : Gives (fun d => tryCatch (a d) (h d)) x := by
  obtain ⟨cost, first⟩ := first
  refine ⟨cost, fun depth fuel deep enough => ?_⟩
  have ran := first depth fuel deep enough
  show tryCatch ((a depth).run fuel) (fun e => (h depth e).run fuel) = _
  rw [ran]
  rfl

/-- A handler that keeps the tag of what it catches changes no fault. -/
theorem Fails.caught {α : Type} {a : Nat → EvalM α} {calls : Bool}
    (h : Nat → Issue → EvalM α) (same : ∀ d e, ∃ e', h d e = throw e' ∧ e'.tag = e.tag)
    (first : Fails a (Faults calls)) :
    Fails (fun d => tryCatch (a d) (h d)) (Faults calls) := by
  obtain ⟨cost, first⟩ := first
  refine ⟨cost, fun depth fuel deep enough => ?_⟩
  obtain ⟨e, ran, holds⟩ := first depth fuel deep enough
  obtain ⟨e', thrown, tag⟩ := same depth e
  refine ⟨e', ?_, by unfold Faults at holds ⊢; rw [tag]; exact holds⟩
  show tryCatch ((a depth).run fuel) (fun e => (h depth e).run fuel) = _
  rw [ran]
  show (h depth e).run fuel = _
  rw [thrown]
  rfl

theorem Fails.thrown {α : Type} {P : Issue → Prop} {e : Issue} (holds : P e) :
    Fails (α := α) (fun _ => throw e) P :=
  ⟨0, fun _ _ _ _ => ⟨e, rfl, holds⟩⟩

/-- What `checkClauses` does with one clause. -/
def checkOne (rt : Runtime) (depth : Nat) (site : Token) (d : Decl Ty) (locals : Values)
    (pre : Bool) (c : Clause Ty) : EvalM Unit := do
  let actual ← try evaluate rt depth locals c.expr catch e =>
    if rt.tableProfile then
      throw {e with owner := some d.name.text, clause := some c.label}
    else throw e
  unless actual == .truth true do
    let t := if pre && site != d.name then site else c.label
    let observedResult := if pre then none else locals.lookup "result"
    throw {Issue.breach t pre d.name.text c.label with observedResult}

theorem checkClauses_eq (rt : Runtime) (depth : Nat) (site : Token) (d : Decl Ty)
    (locals : Values) (pre : Bool) :
    checkClauses rt depth site d locals pre =
      (d.clauses.filter (·.pre == pre)).forM (checkOne rt depth site d locals pre) := by
  rw [checkClauses.eq_def]
  generalize d.clauses = clauses
  induction clauses with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.forIn_cons, List.filter_cons]
    cases kept : c.pre == pre
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact ih
    · simp only [ite_true, List.forM, checkOne, bind_assoc]
      refine congrArg _ (funext fun actual => ?_)
      cases holds : actual == .truth true
      · simp only [Bool.false_eq_true, ite_false]
        rfl
      · simp only [ite_true, pure_bind]
        exact ih

/-! ### The branches of the translation -/

private theorem fault_built {msg : Issue} {out : Flow} {w w' : semantics% Work}
    (h : (semantics% fault) msg w = .ok (out, w')) : ∃ site, out = .stop (.fault site) := by
  rw [(semantics_unfolded% fault)] at h
  obtain ⟨_, _, _, h⟩ := started h
  obtain ⟨_, _, _, h⟩ := started h
  cases h
  exact ⟨_, rfl⟩

/-- A fault of a clause is a fault of the call that checks it. -/
theorem Fails.of_clause {α : Type} {a : Nat → EvalM α} (first : Fails a (Faults false)) :
    Fails a (Faults true) := by
  obtain ⟨cost, first⟩ := first
  refine ⟨cost, fun depth fuel deep enough => ?_⟩
  obtain ⟨e, ran, holds⟩ := first depth fuel deep enough
  exact ⟨e, ran, holds.1, fun none_ => by cases none_⟩

/-- The branches over the clauses `cs`, then `onPass`, do what checking `cs` in the evaluator,
then `after`, does. -/
theorem clauses_sim {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values}
    {site : Token} {d : Decl Ty} {pre : Bool} {ty : Ty}
    {onPass : StateT (semantics% Work) (Except String) Flow} {after : Nat → EvalM Value}
    (ih : ∀ below < depth, Simulates v rt s below) (inClause : s.calls = false)
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (passed : ∀ w w' out, onPass w = .ok (out, w') → Sim v true ty (out.run v) after) :
    ∀ (cs : List (Clause Ty)) (fuel : Nat) (w w' : semantics% Work) (out : Flow), fuel ≤ depth →
      (∀ c ∈ cs, Typed s locals c.expr ∧ c.expr.ty = .bool) →
      (semantics% clauses) fuel ctx cs (some site) onPass w = .ok (out, w') →
      Sim v true ty (out.run v)
        (fun below => cs.forM (checkOne rt below site d values pre) >>= fun _ => after below) := by
  intro cs
  induction cs with
  | nil =>
    intro fuel w w' out _ _ h
    cases fuel with
    | zero => rw [(semantics_unfolded% clauses)] at h; cases h
    | succ fuel =>
      rw [(semantics_unfolded% clauses)] at h
      exact passed _ _ _ h
  | cons c rest more =>
    intro fuel w w' out bound typed h
    cases fuel with
    | zero => rw [(semantics_unfolded% clauses)] at h; cases h
    | succ fuel =>
      rw [(semantics_unfolded% clauses)] at h
      dsimp only at h
      obtain ⟨check, m, ran, h⟩ := started h
      obtain ⟨typedHere, boolean⟩ := typed c (List.mem_cons_self ..)
      have sim := ih fuel (by omega) _ _ _ _ _ _ _ typedHere (by exact names) (by exact constants)
        (by exact translated) evaluated ran
      rw [inClause, boolean] at sim
      simp only [List.forM, checkOne, bind_assoc]
      rcases next_run v _ check _ _ _ h with ⟨x, m1, m2, u, returns, last, same⟩ | ⟨other, same⟩
      · rw [returns] at sim
        obtain ⟨value, gives, stands⟩ := sim
        obtain ⟨b, rfl⟩ := truth_of_bool stands.typed
        have denotes := stands.denotes
        cases x <;> simp only [Denotes] at denotes
        rename_i condition
        subst denotes
        dsimp only at last
        simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false] at last
        obtain ⟨failure, _, failed, last⟩ := started last
        obtain ⟨rest_, _, tail, last⟩ := started last
        obtain ⟨where_, rfl⟩ := fault_built failed
        cases last
        rw [same]
        have caught := gives.caught (fun _ e => if rt.tableProfile then
          throw {e with owner := some d.name.text, clause := some c.label} else throw e)
        cases holds : condition.eval v
        · simp only [Flow.run, holds, Bool.false_eq_true, ite_false]
          rw [holds] at caught
          refine Gives.fails caught ?_
          simp only [show (Value.truth false == Value.truth true) = false from rfl,
            Bool.false_eq_true, ite_false]
          repeat' apply Fails.bind
          refine Fails.thrown ⟨?_, ?_⟩
          · cases pre <;> simp [Issue.breach]
          · intro none_
            cases none_
        · simp only [Flow.run, holds, ite_true]
          rw [holds] at caught
          have sequel := more fuel _ _ _ (by omega)
            (fun c member => typed c (List.mem_cons_of_mem _ member)) tail
          try simp only [show (Value.truth true == Value.truth true) = true from rfl, ite_true,
            pure_bind]
          cases exit : rest_.run v with
          | returned y =>
            rw [exit] at sequel
            obtain ⟨final, done, stands⟩ := sequel
            exact ⟨final, caught.bind done, stands⟩
          | fault n =>
            rw [exit] at sequel
            exact caught.fails sequel
          | outside =>
            rw [exit] at sequel
            exact sequel.elim
      · rw [same]
        cases exit : check.run v with
        | returned x => exact (other x exit).elim
        | outside => rw [exit] at sim; exact sim.elim
        | fault n =>
          rw [exit] at sim
          refine Fails.bind (Fails.of_clause (Fails.caught _ (fun _ e => ?_) sim))
          split
          · exact ⟨_, rfl, rfl⟩
          · exact ⟨_, rfl, rfl⟩

end Pendula.Proof
