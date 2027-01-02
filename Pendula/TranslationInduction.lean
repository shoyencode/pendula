import Pendula.TranslationCall
import Pendula.TranslationCase
import Pendula.TranslationOperators
import Pendula.TranslationSimple
import Pendula.TranslationTableUpdates

/-!
The induction on the translation: what it builds from a typed expression does what the evaluator
does (`Simulates`), at every depth.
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

private theorem fine_fields {records : List RecordDecl} {fields : List (String × Ty)}
    (fine : FineFields records fields) : ∀ p ∈ fields, p.2 ≠ .math := by
  induction fields with
  | nil => intro p member; cases member
  | cons first rest ih =>
    obtain ⟨name, ty⟩ := first
    simp only [FineFields] at fine
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact fine.1
    · exact ih fine.2.2 p member

private theorem Typed.fine {s : Signature} {locals : List (String × Ty)} {e : K}
    (typed : Typed s locals e) : Fine s.records e.ty := by
  cases typed with
  | node _ fine _ => exact fine

/-- The translation does what the evaluator does, whatever the depth, on what is read against
checked declarations. -/
theorem simulates (v : Assignment) (rt : Runtime) (depth : Nat) (s : Signature)
    (checked : Checked s) : Simulates v rt s depth := by
  induction depth using Nat.strongRecOn generalizing s with
  | _ depth ih =>
    intro ctx locals values expr w w' out typed names constants translated evaluated h
    cases depth with
    | zero => rw [(semantics_unfolded% evaluate)] at h; cases h
    | succ depth =>
      have here : Simulates v rt s depth := ih depth (Nat.lt_succ_self _) s checked
      have facts : Facts s := by
        cases checked with
        | mk facts => exact facts
      obtain ⟨t, ty, op, args⟩ := expr
      have node := typed
      cases node with
      | node shape fine children =>
        change Sim v s.calls ty (out.run v) (fun d => evaluate rt d values (.node t ty op args))
        have child : ∀ a index, (a, index) ∈ args.zipIdx →
            Typed s (childLocals locals op args index) a := fun a index member =>
          children (a, index) member
        unfold Shape at shape
        split at shape
        · exact number_sim _ typed h
        · exact boolean_sim _ typed h
        · exact ref_sim _ typed names constants h
        · exact call_sim (fun below le s' ok => ih below (Nat.lt_succ_of_le le) s' ok) checked _ _
            typed names constants translated evaluated h
        · refine record_sim (fun below le => ih below (Nat.lt_succ_of_le le) s checked) _ _ _
            (fun layout is => ?_) typed names constants translated evaluated h
          rw [is] at fine
          simp only [Fine] at fine
          exact ⟨fine.1, fine_fields fine.2⟩
        · exact field_sim here _ _ typed names constants translated evaluated h
        · exact empty_sim _ typed h
        · rename_i table key
          obtain ⟨name, capacity, payload, record, tableTy, found, _, shape⟩ := shape
          have tableFine := (child table 0 (by simp)).fine
          rw [tableTy] at tableFine
          simp only [Fine] at tableFine
          obtain ⟨_, other, found', layout⟩ := tableFine
          rw [found] at found'
          cases found'
          refine get_sim (fun below le => ih below (Nat.lt_succ_of_le le) s checked) _ _
            (fun _ _ _ is => ?_) typed names constants translated evaluated h
          rw [shape] at is
          cases is
          exact layout
        · rename_i table key quantity holder
          refine insert_sim (fun below le => ih below (Nat.lt_succ_of_le le) s checked) _ _ _ _
            (fun name capacity payload is => ?_) typed names constants translated evaluated h
          have tableFine := (child table 0 (by simp)).fine
          rw [is] at tableFine
          simp only [Fine] at tableFine
          exact tableFine.1
        · rename_i table key
          refine remove_sim (fun below le => ih below (Nat.lt_succ_of_le le) s checked) _ _
            (fun name capacity payload is => ?_) typed names constants translated evaluated h
          have tableFine := (child table 0 (by simp)).fine
          rw [is] at tableFine
          simp only [Fine] at tableFine
          exact tableFine.1
        · rename_i symbol x y
          by_cases implication : symbol = "implies"
          · subst implication
            exact implies_sim here _ _ typed names constants translated evaluated h
          · refine binary_sim here _ ?_ _ _ typed names constants translated evaluated h
            obtain ⟨_, known⟩ := shape
            rcases known with ⟨is, _⟩ | ⟨is, _⟩ | ⟨is, _⟩ | ⟨is, _⟩ <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at is ⊢ <;>
              grind
        · exact negate_sim here _ typed names constants translated evaluated h
        · exact widen_sim here _ typed names constants translated evaluated h
        · exact branch_sim here _ _ _ typed names constants translated evaluated h
        · refine success_sim here _ (fun payload errors is => ?_) typed names constants translated
            evaluated h
          have output := facts.output
          rw [is] at output
          simp only [Fine] at output
          exact output.1
        · exact failure_sim _ typed h
        · exact bind_sim here _ _ _ typed names constants translated evaluated h
        · exact case_sim here _ _ _ _ _ typed names constants translated evaluated h
        · exact shape.elim

end Pendula.Proof
