import ProofStock

set_option autoImplicit false

namespace Pendula.StockSequence

open StockInvariant

variable {Id Holder : Type} [DecidableEq Id]

structure Restored (before restored : State Id Holder) (target : Id) : Prop where
  available : restored.available = before.available
  targetAbsent : restored.observe target = none
  frame : before.Frame restored target

def Seq1 (before : State Id Holder) (target : Id)
    (reservation : Except Refusal (State Id Holder))
    (annulation : State Id Holder → Except Refusal (State Id Holder)) : Prop :=
  ∃ reserved restored, reservation = .ok reserved ∧
    annulation reserved = .ok restored ∧ Restored before restored target

theorem seq_1 (s : State Id Holder) (id : Id) (request : Int32) (holder : Holder)
    (valid : s.Valid) (fresh : s.observe id = none) (positive : ¬ request.toInt ≤ 0)
    (fits : request.toInt.toNat ≤ s.available) :
    Seq1 s id (reserve s id request holder) (fun reserved => cancel reserved id) := by
  obtain ⟨reserved, res, debit, present, _⟩ := res_succes s id request holder positive fresh fits
  have resPost := res_preserves s id request holder valid
  rw [res] at resPost
  change reserved.Valid ∧ s.Frame reserved id ∧ reserved.used = s.used at resPost
  obtain ⟨restored, ann, credit, absent, _⟩ := ann_succes reserved id resPost.1 present
  have annPost := ann_preserves reserved id resPost.1
  rw [ann] at annPost
  change restored.Valid ∧ reserved.Frame restored id ∧ restored.used = reserved.used at annPost
  refine ⟨reserved, restored, res, ann, credit.trans debit, absent, ?_⟩
  exact ⟨annPost.2.1.1.trans resPost.2.1.1,
    fun other distinct => (annPost.2.1.2 other distinct).trans (resPost.2.1.2 other distinct)⟩

def s2 : State Nat Nat := ⟨10, 12, [(2, ⟨2, 82⟩)], by decide⟩

theorem s2_observations :
    s2.Valid ∧
      match reserve s2 1 3 71 with
      | .error _ => False
      | .ok reserved =>
        reserved.available = 7 ∧ reserved.total = 12 ∧
        reserved.observe 1 = some ⟨3, 71⟩ ∧ reserved.observe 2 = some ⟨2, 82⟩ ∧
          match cancel reserved 1 with
          | .error _ => False
          | .ok restored =>
            restored.available = 10 ∧ restored.total = 12 ∧ restored.observe 1 = none ∧
            restored.observe 2 = some ⟨2, 82⟩ ∧ restored.observe 3 = none := by
  exact ⟨by unfold State.Valid; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def lostReturn : State Nat Nat := { s2 with available := 7 }

theorem s2_missing_restitution :
    lostReturn.Valid ∧ s2.Frame lostReturn 1 ∧ lostReturn.observe 1 = none ∧
      lostReturn.used ≠ s2.used ∧ ¬ Restored s2 lostReturn 1 := by
  refine ⟨by unfold State.Valid; decide, ⟨rfl, fun _ _ => rfl⟩, rfl, by decide, ?_⟩
  exact fun restored => (by decide : lostReturn.available ≠ s2.available) restored.available

private def changedHolder : State Nat Nat := ⟨10, 12, [(2, ⟨2, 71⟩)], by decide⟩

theorem s2_changed_holder :
    changedHolder.Valid ∧ changedHolder.used = s2.used ∧ changedHolder.available = 10 ∧
      changedHolder.observe 1 = none ∧ changedHolder.observe 2 = some ⟨2, 71⟩ ∧
      ¬ Restored s2 changedHolder 1 := by
  refine ⟨by unfold State.Valid; decide, rfl, rfl, rfl, rfl, ?_⟩
  intro restored
  have changed : changedHolder.observe 2 ≠ s2.observe 2 := by decide
  exact changed (restored.frame.2 2 (by decide))

theorem s2_initial_refusal :
    Seq1 s2 1 (reserve s2 1 3 71) (fun reserved => cancel reserved 1) ∧
      ¬ Seq1 s2 1 (.error .insufficient) (fun reserved => cancel reserved 1) := by
  refine ⟨seq_1 s2 1 3 71 s2_observations.1 rfl (by decide) (by decide), ?_⟩
  intro ⟨_, _, res, _⟩
  cases res

#print axioms seq_1
#print axioms s2_observations
#print axioms s2_missing_restitution
#print axioms s2_changed_holder
#print axioms s2_initial_refusal

end Pendula.StockSequence
