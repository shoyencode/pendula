import Pendula.TranslationInduction

/-!
The preconditions of a function, and the postconditions of a candidate result, as `describe`
translates them: at no call site, where a clause that does not hold excludes the input.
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

/-- The tag of a clause that does not hold. -/
def breachTag (pre : Bool) : String := if pre then "PRECONDITION" else "POSTCONDITION"

/-- What the evaluator does on the clauses, as the exit of their translation says. -/
def Judged (result : Sym) (pre : Bool) (reading : Nat → EvalM Unit) : Exit → Prop
  | .returned x => x = result ∧ Gives reading ()
  | .outside => Fails reading fun e => e.tag = breachTag pre
  | .fault _ => Fails reading (Faults false)

theorem root_clauses {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {d : Decl Ty}
    {pre : Bool} {result : Sym}
    (ih : ∀ below < depth, Simulates v rt s below) (inClause : s.calls = false)
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program) :
    ∀ (cs : List (Clause Ty)) (fuel : Nat) (w w' : semantics% Work) (out : Flow), fuel ≤ depth →
      (∀ c ∈ cs, Typed s locals c.expr ∧ c.expr.ty = .bool ∧ c.pre = pre) →
      (semantics% clauses) fuel ctx cs none (pure ((semantics% ret) result)) w = .ok (out, w') →
      Judged result pre (fun below => cs.forM (checkOne rt below d.name d values pre))
        (out.run v) := by
  intro cs
  induction cs with
  | nil =>
    intro fuel w w' out _ _ h
    cases fuel with
    | zero => rw [(semantics_unfolded% clauses)] at h; cases h
    | succ fuel =>
      rw [(semantics_unfolded% clauses)] at h
      cases h
      exact ⟨rfl, Gives.pure _⟩
  | cons c rest more =>
    intro fuel w w' out bound typed h
    cases fuel with
    | zero => rw [(semantics_unfolded% clauses)] at h; cases h
    | succ fuel =>
      rw [(semantics_unfolded% clauses)] at h
      dsimp only at h
      obtain ⟨check, m, ran, h⟩ := started h
      obtain ⟨typedHere, boolean, here⟩ := typed c (List.mem_cons_self ..)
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
        have caught := gives.caught (fun _ e => if rt.tableProfile then
          throw {e with owner := some d.name.text, clause := some c.label} else throw e)
        -- Both translations of a clause run alike: the tail, or outside.
        have turned : ∃ tail m3 m4,
            (semantics% clauses) fuel ctx rest none (pure ((semantics% ret) result)) m3 =
              .ok (tail, m4) ∧
            u.run v = if condition.eval v then tail.run v else .outside := by
          simp only [Option.isNone_none, Bool.and_true] at last
          split at last
          · obtain ⟨tail, m4, ran_, last⟩ := started last
            cases last
            exact ⟨tail, _, _, ran_, rfl⟩
          · obtain ⟨failure, _, failed, last⟩ := started last
            cases failed
            obtain ⟨tail, m4, ran_, last⟩ := started last
            cases last
            exact ⟨tail, _, _, ran_, rfl⟩
        obtain ⟨tail, m3, m4, ran_, exits⟩ := turned
        rw [same, exits]
        cases holds : condition.eval v
        · simp only [Bool.false_eq_true, ite_false, Judged]
          rw [holds] at caught
          refine Gives.fails caught ?_
          simp only [show (Value.truth false == Value.truth true) = false from rfl,
            Bool.false_eq_true, ite_false]
          repeat' apply Fails.bind
          refine Fails.thrown ?_
          cases pre <;> simp [Issue.breach, breachTag]
        · simp only [ite_true]
          rw [holds] at caught
          have sequel := more fuel _ _ _ (by omega)
            (fun c member => typed c (List.mem_cons_of_mem _ member)) ran_
          try simp only [show (Value.truth true == Value.truth true) = true from rfl, ite_true,
            pure_bind]
          cases exit : tail.run v with
          | returned y =>
            rw [exit] at sequel
            exact ⟨sequel.1, caught.bind sequel.2⟩
          | outside => rw [exit] at sequel; exact caught.fails sequel
          | fault n => rw [exit] at sequel; exact caught.fails sequel
      · rw [same]
        cases exit : check.run v with
        | returned x => exact (other x exit).elim
        | outside => rw [exit] at sim; exact sim.elim
        | fault n =>
          rw [exit] at sim
          refine Fails.bind (Fails.caught _ (fun _ e => ?_) sim)
          split
          · exact ⟨_, rfl, rfl⟩
          · exact ⟨_, rfl, rfl⟩

end Pendula.Proof
