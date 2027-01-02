import Pendula.TranslationSim

/-!
The induction (`Simulates`) over a list of arguments, and the case of a record literal.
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

/-- The symbolic arguments stand for the values, each of its type. -/
inductive StandsAll (v : Assignment) : List Ty → List Sym → List Value → Prop
  | nil : StandsAll v [] [] []
  | cons {ty x value types syms values} : Stands v ty x value → StandsAll v types syms values →
      StandsAll v (ty :: types) (x :: syms) (value :: values)

/-- Translating the arguments, in order, then `k` on all of them: the evaluator reads them in the
same order, and stops at the first one that the model faults on. -/
theorem arguments_sim {v : Assignment} {rt : Runtime} {s : Signature}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values}
    {k : List Sym → StateT (semantics% Work) (Except String) Flow}
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program) :
    ∀ (args : List K) (depth : Nat) (seen : List Sym) (w w' : semantics% Work) (out : Flow),
      (∀ d < depth, Simulates v rt s d) → (∀ a ∈ args, Typed s locals a) →
      (semantics% arguments) depth ctx args seen k w = .ok (out, w') →
      (∃ syms found m m' u, StandsAll v (args.map Tree.ty) syms found ∧
          Gives (fun d => args.mapM (evaluate rt d values)) found ∧
          k (seen.reverse ++ syms) m = .ok (u, m') ∧ out.run v = u.run v) ∨
        (∃ site, out.run v = .fault site ∧
          Fails (fun d => args.mapM (evaluate rt d values)) (Faults s.calls)) := by
  intro args
  induction args with
  | nil =>
    intro depth seen w w' out _ _ h
    cases depth with
    | zero => rw [(semantics_unfolded% arguments)] at h; cases h
    | succ depth =>
      rw [(semantics_unfolded% arguments)] at h
      dsimp only at h
      refine .inl ⟨[], [], w, w', out, .nil, Gives.pure [], ?_, rfl⟩
      rw [List.append_nil]
      exact h
  | cons a rest ih =>
    intro depth seen w w' out simulates typed h
    cases depth with
    | zero => rw [(semantics_unfolded% arguments)] at h; cases h
    | succ depth =>
      rw [(semantics_unfolded% arguments)] at h
      dsimp only at h
      obtain ⟨first, m, ran, h⟩ := started h
      have one := simulates depth (Nat.lt_succ_self _) _ _ _ _ _ _ _
        (typed a List.mem_cons_self) names constants translated evaluated ran
      simp only [List.mapM_cons, List.map_cons]
      rcases next_run v _ first _ _ _ h with ⟨x, n, n', u, returns, turned, same⟩ | ⟨other, same⟩
      · rw [returns] at one
        obtain ⟨value, gives, stands⟩ := one
        rcases ih depth (x :: seen) _ _ _ (fun d lt => simulates d (Nat.lt_succ_of_lt lt))
            (fun b member => typed b (List.mem_cons_of_mem _ member)) turned with
          ⟨syms, found, m1, m2, u1, all, allGive, done, equal⟩ | ⟨site, faulted, fails⟩
        · refine .inl ⟨x :: syms, value :: found, m1, m2, u1, .cons stands all,
            gives.bind (allGive.bind (Gives.pure _)), ?_, by rw [same, equal]⟩
          rw [List.reverse_cons, List.append_assoc] at done
          exact done
        · exact .inr ⟨site, by rw [same, faulted], gives.fails fails.bind⟩
      · cases exit : first.run v with
        | returned x => exact (other x exit).elim
        | outside => rw [exit] at one; exact one.elim
        | fault site =>
          rw [exit] at one
          exact .inr ⟨site, by rw [same, exit], Fails.bind one⟩

/-! ### Records -/

private theorem StandsAll.lengths {v : Assignment} {types : List Ty} {syms : List Sym}
    {found : List Value} (all : StandsAll v types syms found) :
    syms.length = types.length ∧ found.length = types.length := by
  induction all with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem ordered_eq {α : Type} (layout : List (String × Ty)) (labels : List Token)
    (values : List α) (labelled : labels.length = layout.length)
    (counted : values.length = layout.length) :
    orderedFields layout labels values = layout.mapM fun p =>
      (((labels.map (·.text)).zip values).lookup p.1).bind fun x => some (p.1, x) := by
  unfold orderedFields
  rw [labelled, counted, beq_self_eq_true]
  rfl

private theorem lookup_field {v : Assignment} {layout : List (String × Ty)} {name : String} :
    ∀ (labels : List Token) (types : List Ty) (syms : List Sym) (found : List Value),
      StandsAll v types syms found → (∀ p ∈ labels.zip types, layout.lookup p.1.text = some p.2) →
      ∀ x, ((labels.map (·.text)).zip syms).lookup name = some x →
        ∃ ty value, layout.lookup name = some ty ∧
          ((labels.map (·.text)).zip found).lookup name = some value ∧ Stands v ty x value := by
  intro labels
  induction labels with
  | nil => intro _ _ _ _ _ x h; cases h
  | cons label labels ih =>
    intro types syms found all typed x h
    cases all with
    | nil => cases h
    | @cons ty y value types syms found stands all =>
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h ⊢
      cases same : name == label.text <;> simp only [same] at h ⊢
      · exact ih types syms found all (fun p member => typed p (List.mem_cons_of_mem _ member)) x h
      · cases h
        have head := typed (label, ty) List.mem_cons_self
        rw [← eq_of_beq same] at head
        exact ⟨ty, value, head, rfl, stands⟩

private theorem lookup_own {layout : List (String × Ty)} (distinct : (layout.map (·.1)).Nodup) :
    ∀ p ∈ layout, layout.lookup p.1 = some p.2 := by
  induction layout with
  | nil => intro p member; cases member
  | cons head rest ih =>
    intro p member
    obtain ⟨name, ty⟩ := head
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · have other : (p.1 == name) = false := by
        refine beq_eq_false_iff_ne.mpr fun same => distinct.1 ?_
        exact List.mem_map.mpr ⟨p, member, same⟩
      simp only [List.lookup_cons, other]
      exact ih distinct.2 p member

/-- The fields that `orderedFields` picks, on both sides, stand for each other. -/
private theorem picked {v : Assignment} {layout : List (String × Ty)}
    {syms : List (String × Sym)} {found : List (String × Value)}
    (each : ∀ name x, syms.lookup name = some x →
      ∃ ty value, layout.lookup name = some ty ∧ found.lookup name = some value ∧
        Stands v ty x value) :
    ∀ (fields : List (String × Ty)),
      (∀ p ∈ fields, layout.lookup p.1 = some p.2) → (∀ p ∈ fields, p.2 ≠ .math) →
      ∀ ordered, fields.mapM (fun p => (syms.lookup p.1).bind fun x => some (p.1, x)) =
          some ordered →
        ∃ parts, fields.mapM (fun p => (found.lookup p.1).bind fun x => some (p.1, x)) =
            some parts ∧ DenotesFields v fields ordered parts ∧ ShortFields v fields ordered ∧
          (evaluator_private% fieldsMatch) fields parts = true := by
  intro fields
  induction fields with
  | nil =>
    intro _ _ ordered h
    cases h
    exact ⟨[], rfl, by simp [DenotesFields], by simp [ShortFields], rfl⟩
  | cons head rest ih =>
    intro own plain ordered h
    obtain ⟨name, ty⟩ := head
    simp only [List.mapM_cons] at h ⊢
    cases here : syms.lookup name with
    | none => rw [here] at h; cases h
    | some x =>
      rw [here] at h
      cases there : rest.mapM (fun p => (syms.lookup p.1).bind fun x => some (p.1, x)) with
      | none => rw [there] at h; cases h
      | some others =>
        rw [there] at h
        cases h
        obtain ⟨ty', value, declared, got, stands⟩ := each name x here
        have same := own (name, ty) List.mem_cons_self
        rw [declared] at same
        cases same
        obtain ⟨parts, listed, denoted, short, fits⟩ := ih
          (fun p member => own p (List.mem_cons_of_mem _ member))
          (fun p member => plain p (List.mem_cons_of_mem _ member)) others there
        refine ⟨(name, value) :: parts, by rw [got, listed]; rfl, ?_, ?_, ?_⟩
        · simp only [DenotesFields]
          exact ⟨trivial, stands.denotes, denoted⟩
        · simp only [ShortFields]
          exact ⟨stands.short, short⟩
        · have matched : (evaluator_private% valueMatches) ty value = true := by
            rcases stands.typed with ⟨math, _⟩ | matched
            · exact (plain (name, ty) List.mem_cons_self math).elim
            · exact matched
          show (name == name && (evaluator_private% valueMatches) ty value &&
            (evaluator_private% fieldsMatch) rest parts) = true
          rw [beq_self_eq_true, matched, fits]
          rfl

theorem record_sim {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token}
    {ty : Ty} {w w' : semantics% Work} {out : Flow} (ih : ∀ d ≤ depth, Simulates v rt s d)
    (name : String) (labels : List Token) (args : List K)
    (declared : ∀ layout, ty = .record name layout →
      (layout.map (·.1)).Nodup ∧ ∀ p ∈ layout, p.2 ≠ .math)
    (typed : Typed s locals (.node t ty (.record name labels) args))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.record name labels) args) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.record name labels) args)) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨layout, rfl, _, sized, labelled, each⟩ := shape
    obtain ⟨distinct, plain⟩ := declared layout rfl
    have typed : ∀ a ∈ args, Typed s locals a := by
      intro a member
      obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
      refine children (args[index], index) (List.mem_zipIdx_iff_getElem?.mpr ?_)
      exact List.getElem?_eq_getElem bound
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    cases checked : (name == name && !layout.isEmpty) with
    | false => rw [checked] at h; cases h
    | true =>
      rw [checked] at h
      simp only [evaluate.eq_def rt _ values (.node t (.record name layout) (.record name labels) args),
        List.mapM_subtype, List.unattach_attach]
      refine Sim.visit ?_
      rcases arguments_sim names constants translated evaluated args depth [] _ _ _
          (fun d lt => ih d (Nat.le_of_lt lt)) typed h with
        ⟨syms, found, m1, m2, u, all, gives, done, same⟩ | ⟨site, faulted, fails⟩
      · rw [List.reverse_nil, List.nil_append] at done
        rw [same]
        cases picks : orderedFields layout labels syms with
        | none => rw [picks] at done; cases done
        | some ordered =>
          rw [picks] at done
          cases done
          have count := all.lengths
          rw [List.length_map] at count
          rw [ordered_eq layout labels syms labelled (by omega)] at picks
          obtain ⟨parts, listed, denoted, short, fits⟩ := picked
            (fun field => lookup_field (name := field) labels _ syms found all each) layout (lookup_own distinct) plain
            ordered picks
          refine ⟨.record name parts, gives.bind ?_, ?_, .inr ?_, ?_⟩
          · rw [ordered_eq layout labels found labelled (by omega), listed]
            exact Gives.pure _
          · simp only [Denotes]
            exact ⟨trivial, denoted⟩
          · show (name == name && (evaluator_private% fieldsMatch) layout parts) = true
            rw [beq_self_eq_true, fits]
            rfl
          · simpa only [Short] using short
      · rw [faulted]
        exact fails.bind

end Pendula.Proof
