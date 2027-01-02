import Pendula.TranslationCoverage

/-!
A result written in its slots is read back as a candidate (issue #170). `TranslationCoverage.lean`
proves it of the values that fill the slots: a result also has the tag of an error after them.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

/-! ### The assignment of a result -/

/-- The slots of a result: the payload, then the tag of an error. -/
def encResult : Ty → Value → List Nat
  | .outcome payload _, .success x => enc payload x ++ [0]
  | .outcome payload reasons, .failure r => enc payload (dflt payload) ++ [reasons.idxOf r + 1]
  | ty, x => enc ty x

def padded (n : Nat) (slots : List Nat) : List Nat := slots ++ List.replicate (n - slots.length) 0

/-- A result is read back by `candidate`, and its payload is in range. -/
theorem read_result (d : Decl Ty) (v : Assignment) (right : Bool) (x : Value)
    (plain : PlainOutput d.output)
    (typed : (evaluator_private% valueMatches) d.output x = true) (pre post : List Nat)
    (shape : v = pre ++ padded d.resultSlots (encResult d.output x) ++ post)
    (start : pre.length = d.inputSlots + if right then d.resultSlots else 0) :
    (padded d.resultSlots (encResult d.output x)).length = d.resultSlots ∧
      candidate d v right = .ok x ∧ PayloadInRange d v right := by
  have room : d.output.width ≤ d.resultSlots := Nat.le_max_right _ _
  -- Where a plain value stands at the start of the result, `run'` reads it.
  have readAt : ∀ (ty : Ty), Plain ty → ∀ y, (evaluator_private% valueMatches) ty y = true →
      ∀ rest : List Nat, v = pre ++ enc ty y ++ rest →
        (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
          ty).run' (d.inputSlots + if right then d.resultSlots else 0) = .ok y := by
    intro ty plain y typed rest same
    have here := (read_enc plain y typed).2 pre rest
    rw [← same, start] at here
    change Prod.fst <$> StateT.run _ _ = _
    rw [here]
    rfl
  -- A result that is not a `Result`.
  have whole : ∀ ty : Ty, Plain ty → d.output = ty → encResult ty x = enc ty x →
      (padded d.resultSlots (encResult d.output x)).length = d.resultSlots ∧
        (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
          ty).run' (d.inputSlots + if right then d.resultSlots else 0) = .ok x := by
    intro ty plain same encoded
    rw [same] at typed room shape ⊢
    rw [encoded] at shape ⊢
    have len := (read_enc plain x typed).1
    refine ⟨by simp [padded, len]; omega, ?_⟩
    exact readAt ty plain x typed
      (List.replicate (d.resultSlots - (enc ty x).length) 0 ++ post)
      (by rw [shape]; simp [padded])
  cases out : d.output with
  | outcome ty reasons =>
    rw [out] at plain typed room
    change Plain ty at plain
    rw [width_outcome] at room
    have tagged : ∀ (y : Value) (tag : Nat), (evaluator_private% valueMatches) ty y = true →
        encResult d.output x = enc ty y ++ [tag] →
        (padded d.resultSlots (encResult d.output x)).length = d.resultSlots ∧
          (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
            ty).run' (d.inputSlots + if right then d.resultSlots else 0) = .ok y ∧
          v[(d.inputSlots + if right then d.resultSlots else 0) + ty.width]? = some tag := by
      intro y tag typed encoded
      have len := (read_enc plain y typed).1
      rw [encoded] at shape ⊢
      refine ⟨by simp [padded, len]; omega, ?_, ?_⟩
      · exact readAt ty plain y typed
          (tag :: (List.replicate (d.resultSlots - (ty.width + 1)) 0 ++ post))
          (by rw [shape]; simp [padded, len])
      · rw [shape, ← start]
        simp [padded, List.append_assoc, len]
    have inRange : ∀ y, (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v) ty).run'
          (d.inputSlots + if right then d.resultSlots else 0) = .ok y →
        PayloadInRange d v right := by
      intro y read
      unfold PayloadInRange
      rw [out]
      cases ty <;> first | trivial | exact ⟨y, read⟩
    rw [matches_eq] at typed
    cases x <;> try cases typed
    case success y =>
      obtain ⟨len, read, tag⟩ := tagged y 0 typed (by rw [out]; rfl)
      rw [out] at len
      refine ⟨len, ?_, inRange _ read⟩
      unfold candidate
      simp only [out, tag, read]
      rfl
    case failure r =>
      have member : r ∈ reasons := by simpa using typed
      obtain ⟨len, read, tag⟩ := tagged (dflt ty) (reasons.idxOf r + 1) (dflt_matches plain)
        (by rw [out]; rfl)
      rw [out] at len
      have back : reasons[reasons.idxOf r]? = some r := by
        rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem member),
          List.getElem_idxOf]
      refine ⟨len, ?_, inRange _ read⟩
      unfold candidate
      simp only [out, tag]
      simp [back]
      rfl
  | _ =>
    rw [out] at plain
    obtain ⟨len, read⟩ := whole _ plain out (by cases x <;> rfl)
    rw [out] at len
    refine ⟨len, ?_, by unfold PayloadInRange; rw [out]; trivial⟩
    unfold candidate
    simp only [out]
    exact read

/-- Every type that a result can have has a value. -/
theorem output_matches {ty : Ty} (plain : PlainOutput ty) :
    ∃ x, (evaluator_private% valueMatches) ty x = true := by
  cases ty with
  | outcome payload reasons =>
    refine ⟨.success (dflt payload), ?_⟩
    rw [matches_eq]
    exact dflt_matches plain
  | _ => exact ⟨_, dflt_matches plain⟩

end Pendula.Proof
