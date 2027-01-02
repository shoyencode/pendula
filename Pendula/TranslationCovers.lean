import Pendula.TranslationTypes

/-!
The coverage half of `Faithful` (issue #170): for each obligation, every well-typed input,
with any two results of the return type, has an assignment.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

/-! ### The assignment of inputs and results -/

/-- The slots of a result: the payload, then the tag of an error. -/
def encResult : Ty → Value → List Nat
  | .outcome payload _, .success x => enc payload x ++ [0]
  | .outcome payload reasons, .failure r => enc payload (dflt payload) ++ [reasons.idxOf r + 1]
  | ty, x => enc ty x

def padded (n : Nat) (slots : List Nat) : List Nat := slots ++ List.replicate (n - slots.length) 0

private abbrev reader (v : Assignment) :=
  fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)

/-- The parameters are read back in order, each where the one before ends. -/
private theorem read_params (params : List (Token × Ty)) :
    ∀ (args : List Value), args.length = params.length → (∀ p ∈ params, Plain p.2) →
    (∀ p ∈ params.zip args, (evaluator_private% valueMatches) p.1.2 p.2 = true) →
    ∀ pre post : List Nat,
      let slots := (params.zip args).flatMap fun p => enc p.1.2 p.2
      slots.length = (params.map fun p => p.2.width).sum ∧
      (params.mapM fun (id, ty) => do
          return (Token.text id, ← reader (pre ++ slots ++ post) ty)).run pre.length =
        .ok ((params.map (·.1.text)).zip args, pre.length + slots.length) := by
  induction params with
  | nil =>
    intro args size _ _ pre post
    cases args with
    | nil => exact ⟨rfl, rfl⟩
    | cons => cases size
  | cons q rest ih =>
    intro args size plain typed pre post
    cases args with
    | nil => cases size
    | cons x xs =>
      obtain ⟨id, ty⟩ := q
      obtain ⟨len, read⟩ := read_enc (plain _ List.mem_cons_self) x
        (typed ((id, ty), x) (by simp))
      simp only [List.zip_cons_cons, List.flatMap_cons]
      have other := ih xs (by simpa using size)
        (fun p m => plain p (List.mem_cons_of_mem _ m))
        (fun p m => typed p (by simp [m])) (pre ++ enc ty x) post
      obtain ⟨lens, there⟩ := other
      refine ⟨by simp [len, lens], ?_⟩
      have here : (reader (pre ++ (enc ty x ++
            ((rest.zip xs).flatMap (fun p => enc p.1.2 p.2) ++ post))) ty).run pre.length =
          .ok (x, pre.length + ty.width) := by
        have h := read pre ((rest.zip xs).flatMap (fun p => enc p.1.2 p.2) ++ post)
        simp only [List.append_assoc] at h
        exact h
      simp only [List.append_assoc, List.length_append, len] at here there ⊢
      rw [List.mapM_cons]
      unfold reader at here there ⊢
      simp only [StateT.run_bind, here]
      simp only [Bind.bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at there ⊢
      rw [there]
      simp [Nat.add_assoc]

/-- A result is read back by `candidate`, and its payload is in range. -/
private theorem read_result (d : Decl Ty) (v : Assignment) (right : Bool) (x : Value)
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

/-- The coverage half of `Faithful`. -/
theorem covers (f : Snapshot.Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, ∀ args a b, WellTyped o.decl args →
      (evaluator_private% valueMatches) o.decl.output a = true →
      (evaluator_private% valueMatches) o.decl.output b = true →
      ∃ v w, inputs o.decl v = .ok w ∧ w.inputs.map (·.2) = args ∧
        candidate o.decl v = .ok a ∧ candidate o.decl v true = .ok b ∧
        PayloadInRange o.decl v ∧ PayloadInRange o.decl v true := by
  intro o member args a b ⟨size, typed⟩ aTyped bTyped
  obtain ⟨plain, plainOut⟩ := plain_obligations f tasks h o member
  let slots := (o.decl.params.zip args).flatMap fun p => enc p.1.2 p.2
  let left := padded o.decl.resultSlots (encResult o.decl.output a)
  let right := padded o.decl.resultSlots (encResult o.decl.output b)
  let v := slots ++ left ++ right
  obtain ⟨len, read⟩ := read_params o.decl.params args size plain typed [] (left ++ right)
  have start : slots.length = o.decl.inputSlots := len
  obtain ⟨leftLen, leftRead, leftRange⟩ := read_result o.decl v false a plainOut aTyped
    slots right rfl (by simp [start])
  obtain ⟨_, rightRead, rightRange⟩ := read_result o.decl v true b plainOut bTyped
    (slots ++ left) [] (List.append_nil _).symm
    (by rw [List.length_append, start]; exact congrArg _ leftLen)
  refine ⟨v, {inputs := (o.decl.params.map (·.1.text)).zip args}, ?_, ?_, leftRead, rightRead, leftRange,
    rightRange⟩
  · have same : [] ++ slots ++ (left ++ right) = v := by simp [v]
    change (o.decl.params.mapM fun (id, ty) => do
        return (Token.text id, ← (fromSlots ((replay_private% scalar) ([] ++ slots ++ (left ++ right)))
          Value.record ((replay_private% tableValue) ([] ++ slots ++ (left ++ right)))) ty)).run 0 =
      .ok ((o.decl.params.map (·.1.text)).zip args, 0 + slots.length) at read
    rw [same] at read
    unfold inputs inputBindings
    simp only [StateT.run'_eq, read]
    rfl
  · exact List.map_snd_zip (by simp [size])

end Pendula.Proof
