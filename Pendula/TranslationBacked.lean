import Pendula.TranslationDomain

/-!
The third part of `Faithful` (issue #170): what the model of an obligation accepts stands
for inputs, once the missing slots are written as zeros.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

local elab "replay_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- A symbolic input whose bounds hold is read back, with zeros for the missing slots. -/
theorem read_bounded {ty : Ty} (plain : Plain ty) (v : Assignment) (k : Nat) :
    ∀ (s s' : Nat) (bounds : Formula) (sym : Sym),
      ((semantics% symbolic) ty).run s = .ok ((bounds, sym), s') → bounds.eval v = true →
      s' = s + ty.width ∧ (s + ty.width ≤ (v ++ List.replicate k 0).length →
        ∃ x, (fromSlots ((replay_private% scalar) (v ++ List.replicate k 0)) Value.record
          ((replay_private% tableValue) (v ++ List.replicate k 0)) ty).run s =
            .ok (x, s + ty.width)) := by
  induction plain with
  | i32 =>
    intro s s' bounds sym ran holds
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran
    simp [StateT.run_bind, liftExcept, semantics_unfolded% scalar] at ran
    cases ran
    simp only [Formula.eval, eval_var, eval_const, decide_eq_true_eq] at holds
    rw [width_i32]
    refine ⟨rfl, fun long => ?_⟩
    have here := written v k s (by omega)
    unfold fromSlots
    simp [StateT.run_bind, liftExcept, replay_unfolded% scalar, here, holds]
    exact ⟨_, rfl⟩
  | bool =>
    intro s s' bounds sym ran holds
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran
    simp [StateT.run_bind, liftExcept, semantics_unfolded% scalar] at ran
    cases ran
    simp only [Formula.eval, eval_var, eval_const, decide_eq_true_eq] at holds
    rw [width_bool]
    refine ⟨rfl, fun long => ?_⟩
    have here := written v k s (by omega)
    unfold fromSlots
    simp [StateT.run_bind, liftExcept, replay_unfolded% scalar, here, holds]
    exact ⟨_, rfl⟩
  | table name layout =>
    intro s s' bounds sym ran holds
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran
    simp [StateT.run_bind, liftExcept] at ran
    cases ran
    rw [width_table]
    refine ⟨rfl, fun long => ?_⟩
    obtain ⟨x, here⟩ := read_table v k s name holds long
    refine ⟨x, ?_⟩
    unfold fromSlots
    simp [StateT.run_bind, liftExcept, here]
    rfl
  | record name fields nonempty _ ih =>
    intro s s' bounds sym ran holds
    have list : ∀ (fs : List (String × Ty)), (∀ f ∈ fs, f ∈ fields) → ∀ (s s' : Nat) xs,
        (fromSlots.readFields (semantics% scalar)
          (fun name fields =>
            (((semantics% boundedBindings) fields).1,
              Sym.record name ((semantics% boundedBindings) fields).2))
          (fun name slot =>
            .ok ((tableAt slot).valid, .table name (tableAt slot))) fs).run s = .ok (xs, s') →
        (∀ x ∈ xs, x.2.1.eval v = true) →
        s' = s + (fs.map fun f => f.2.width).sum ∧
        (s + (fs.map fun f => f.2.width).sum ≤ (v ++ List.replicate k 0).length →
          ∃ ys, (fromSlots.readFields ((replay_private% scalar) (v ++ List.replicate k 0))
            Value.record ((replay_private% tableValue) (v ++ List.replicate k 0)) fs).run s =
              .ok (ys, s + (fs.map fun f => f.2.width).sum)) := by
      intro fs
      induction fs with
      | nil =>
        intro _ s s' xs ran _
        cases ran
        exact ⟨rfl, fun _ => ⟨[], rfl⟩⟩
      | cons g rest more =>
        intro inside s s' xs ran all
        obtain ⟨label, t⟩ := g
        rw [fromSlots.readFields] at ran
        obtain ⟨⟨b, y⟩, mid, first, others⟩ := run_of_bind ran
        obtain ⟨ys, last, next, final⟩ := run_of_bind others
        cases final
        obtain ⟨moved, one⟩ := ih (label, t) (inside _ List.mem_cons_self) s mid b y
          (by rw [semantics_unfolded% symbolic]; exact first) (all _ List.mem_cons_self)
        obtain ⟨moved', two⟩ := more (fun h m => inside h (List.mem_cons_of_mem _ m)) mid _ ys next
          (fun x m => all x (List.mem_cons_of_mem _ m))
        dsimp only at moved one
        subst moved
        simp only [List.map_cons, List.sum_cons]
        refine ⟨by omega, fun long => ?_⟩
        obtain ⟨x, here⟩ := one (by omega)
        obtain ⟨zs, there⟩ := two (by omega)
        refine ⟨(label, x) :: zs, ?_⟩
        simp only [fromSlots.readFields, StateT.run_bind, here]
        simp only [Bind.bind, Except.bind]
        rw [there]
        simp only [Nat.add_assoc]
        rfl
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran
    have empty : fields.isEmpty = false := by cases fields <;> simp_all
    simp only [empty, Bool.false_eq_true, ite_false] at ran
    obtain ⟨xs, m, read, final⟩ := run_of_bind ran
    cases final
    obtain ⟨moved, there⟩ := list fields (fun _ m => m) s _ xs read (bounds_all v xs holds)
    rw [width_record]
    refine ⟨moved, fun long => ?_⟩
    obtain ⟨ys, here⟩ := there long
    refine ⟨.record name ys, ?_⟩
    unfold fromSlots
    simp only [empty, Bool.false_eq_true, ite_false, StateT.run_bind, here]
    rfl

/-- Each parameter whose bounds hold is read back, one after the other. -/
private theorem read_bounded_params (v : Assignment) (k : Nat) (params : List (Token × Ty)) :
    (∀ p ∈ params, Plain p.2) → ∀ (s s' : Nat) xs,
      (params.mapM fun (id, ty) => do
        return (Token.text id, ← (semantics% symbolic) ty)).run s = .ok (xs, s') →
      (∀ x ∈ xs, x.2.1.eval v = true) →
      s' = s + (params.map fun p => p.2.width).sum ∧
      (s + (params.map fun p => p.2.width).sum ≤ (v ++ List.replicate k 0).length →
        ∃ ys, (params.mapM fun (id, ty) => do
          return (Token.text id, ← fromSlots ((replay_private% scalar) (v ++ List.replicate k 0))
            Value.record ((replay_private% tableValue) (v ++ List.replicate k 0)) ty)).run s =
            .ok (ys, s + (params.map fun p => p.2.width).sum)) := by
  induction params with
  | nil =>
    intro _ s s' xs ran _
    cases ran
    exact ⟨rfl, fun _ => ⟨[], rfl⟩⟩
  | cons g rest more =>
    intro plain s s' xs ran all
    obtain ⟨id, t⟩ := g
    rw [List.mapM_cons] at ran
    obtain ⟨x, mid, first, others⟩ := run_of_bind ran
    obtain ⟨ys, last, next, final⟩ := run_of_bind others
    cases final
    obtain ⟨⟨b, y⟩, m, read, made⟩ := run_of_bind first
    cases made
    obtain ⟨moved, one⟩ := read_bounded (plain (id, t) List.mem_cons_self) v k s mid b y read
      (all _ List.mem_cons_self)
    obtain ⟨moved', two⟩ := more (fun p m => plain p (List.mem_cons_of_mem _ m)) mid _ ys next
      (fun x m => all x (List.mem_cons_of_mem _ m))
    dsimp only at moved one
    subst moved
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun long => ?_⟩
    obtain ⟨x, here⟩ := one (by omega)
    obtain ⟨zs, there⟩ := two (by omega)
    refine ⟨(id.text, x) :: zs, ?_⟩
    rw [List.mapM_cons]
    simp only [StateT.run_bind, here]
    simp only [Bind.bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at there ⊢
    rw [there]
    simp only [Nat.add_assoc]

/-- What the entry of a model accepts meets the bounds of its inputs. -/
private theorem bounds_of_accepted (ctx : semantics% Context) (w w' : semantics% Work)
    (model : Model) (h : ((semantics% describe) ctx).run w = .ok (model, w')) :
    ∃ params, inputBindings (declOf ctx) (semantics% symbolic) = .ok params ∧
      ∀ v, (model.entry.run v).accepted = true →
        ((semantics% boundedBindings) params).1.eval v = true := by
  rw [semantics_unfolded% describe] at h
  obtain ⟨params, _, bound, h⟩ := run_of_bind h
  refine ⟨params, ?_, ?_⟩
  · unfold declOf
    cases r : inputBindings ((semantics% Context.decl) ctx) (semantics% symbolic) with
    | error e => rw [r] at bound; cases bound
    | ok a => rw [r] at bound; cases bound; rfl
  · dsimp only at h
    obtain ⟨allowed, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    cases h
    intro v accepted
    cases holds : ((semantics% boundedBindings) params).1.eval v with
    | true => rfl
    | false =>
      split at accepted <;> simp [Flow.run, holds, Exit.accepted] at accepted

/-- The third part of `Faithful`. -/
theorem backed (f : Snapshot.Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, o.notBuilt = false → ∀ v, (o.model.entry.run v).accepted = true →
      ∃ v' w, inputs o.decl v' = .ok w ∧ (o.model.entry.run v').accepted = true := by
  intro o member built v accepted
  obtain ⟨ctx, w, w', model, ran, same, kept, sites, _⟩ := described f tasks h o member
  have fits : model.fits = true := by
    cases r : model.fits with
    | true => rfl
    | false =>
      rw [r] at sites
      simp [Obligation.notBuilt, sites] at built
  have whole : o.model = model := by
    rw [kept]
    unfold Model.budgeted
    rw [fits]
    rfl
  rw [whole] at accepted ⊢
  obtain ⟨params, bindings, domain⟩ := bounds_of_accepted ctx w w' model ran
  have holds := domain v accepted
  have plain := (plain_of_describe ctx w w' model ran).1
  -- The missing slots are written as zeros: no formula sees the difference.
  let k := o.decl.inputSlots
  have padded : ∀ flow : Flow, flow.run (v ++ List.replicate k 0) = flow.run v := by
    intro flow
    induction flow with
    | stop out => rfl
    | branch g y n yes no => simp only [Flow.run, eval_padded, yes, no]
    | restrict g y inner => simp only [Flow.run, eval_padded, inner]
  -- The parameters are read from the bounds that the entry has checked.
  unfold inputBindings at bindings
  have whole' : ∃ out, ((declOf ctx).params.mapM fun (id, ty) => do
      return (Token.text id, ← (semantics% symbolic) ty)).run 0 = .ok out ∧ out.1 = params := by
    cases r : ((declOf ctx).params.mapM fun (id, ty) => do
        return (Token.text id, ← (semantics% symbolic) ty)).run 0 with
    | ok out =>
      refine ⟨out, rfl, ?_⟩
      simp only [StateT.run'_eq, r] at bindings
      cases bindings
      rfl
    | error e =>
      simp only [StateT.run'_eq, r] at bindings
      cases bindings
  obtain ⟨⟨xs, last⟩, read, rfl⟩ := whole'
  obtain ⟨_, there⟩ := read_bounded_params v k _ plain 0 last xs read
    (bounds_all v xs holds)
  have slots : o.decl = declOf ctx := same
  obtain ⟨ys, here⟩ := there (by
    simp only [k, slots, Decl.inputSlots, List.length_append, List.length_replicate]
    omega)
  refine ⟨v ++ List.replicate k 0, {inputs := ys}, ?_, by rw [padded]; exact accepted⟩
  unfold inputs inputBindings
  rw [slots]
  simp only [StateT.run'_eq, here]
  rfl

end Pendula.Proof
