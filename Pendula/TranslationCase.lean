import Pendula.TranslationSim

/-!
The case of the induction (`Simulates`) for `case`.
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

private theorem branch_child {errors : List String} {branches : List K} {reason : String}
    {body : K} (found : (errors.zip branches).lookup reason = some body) (subject ok : K) :
    ∃ index, (body, index + 2) ∈ (subject :: ok :: branches).zipIdx := by
  obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp (mem_of_lookup_zip found)
  refine ⟨index, List.mem_zipIdx_iff_getElem?.mpr ?_⟩
  simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem bound]

theorem case_sim {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token}
    {ty : Ty} {w w' : semantics% Work} {out : Flow} (ih : Simulates v rt s depth)
    (name : String) (errors : List String) (subject ok : K) (branches : List K)
    (typed : Typed s locals (.node t ty (.cases name errors) (subject :: ok :: branches)))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx
      (.node t ty (.cases name errors) (subject :: ok :: branches)) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v) (fun d => evaluate rt d values
      (.node t ty (.cases name errors) (subject :: ok :: branches))) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨payload, reasons, kind, _, _, okType, branchTypes⟩ := shape
    have one : Typed s locals subject := by
      have child := children (subject, 0) (by simp)
      simpa only [childLocals, List.map_cons, kind] using child
    have two : Typed s ((name, payload) :: locals) ok := by
      have child := children (ok, 1) (by simp)
      simpa only [childLocals, List.map_cons, kind] using child
    have others : ∀ reason body, (errors.zip branches).lookup reason = some body →
        Typed s locals body ∧ body.ty = ty := by
      intro reason body found
      obtain ⟨index, member⟩ := branch_child found subject ok
      have child := children (body, index + 2) member
      exact ⟨by simpa only [childLocals, List.map_cons, kind] using child,
        branchTypes body (mem_of_lookup_zip found)⟩
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    rw [kind] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨inner, m', ran, h⟩ := started h
    have sim := ih _ _ _ _ _ _ _ one names constants translated evaluated ran
    rw [kind] at sim
    simp only [evaluate.eq_def rt _ values (.node t ty (.cases name errors) (subject :: ok :: branches))]
    refine Sim.visit (Sim.seq sim (next_run v _ inner _ _ _ h)
      fun x value _ _ u ⟨stands, fits, short⟩ ran => ?_)
    rcases fits with ⟨math, _⟩ | fits
    · cases math
    cases value with
    | success carried =>
      obtain ⟨y, rfl⟩ : ∃ y, x = .success y := by
        cases x <;> simp only [Denotes] at stands
        exact ⟨_, rfl⟩
      simp only [Denotes] at stands
      simp only [Short] at short
      dsimp only at ran
      have bound : Stands v payload y carried := ⟨stands, .inr fits, short⟩
      have after := ih _ _ _ _ _ _ _ two (by exact .cons bound names) (by exact constants)
        (by exact translated) evaluated ran
      rw [okType] at after
      exact after
    | failure reason =>
      obtain ⟨index, rfl⟩ : ∃ index, x = .failure index := by
        cases x <;> simp only [Denotes] at stands
        exact ⟨_, rfl⟩
      simp only [Denotes] at stands
      dsimp only at ran
      rw [stands] at ran
      dsimp only at ran
      cases found : (errors.zip branches).lookup reason with
      | none => rw [found] at ran; cases ran
      | some body =>
        rw [found] at ran
        obtain ⟨typedBody, same⟩ := others reason body found
        have after := ih _ _ _ _ _ _ _ typedBody names constants translated evaluated ran
        rw [same] at after
        dsimp only
        split
        · rename_i none_
          rw [found] at none_
          cases none_
        · rename_i other some_
          rw [found] at some_
          cases some_
          exact after
    | _ => cases fits

end Pendula.Proof
