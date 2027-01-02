import Pendula.TranslationCoverage

/-!
The parameters and the result of an obligation have types that an assignment can hold
(`Plain`): `obligations` would have refused the function otherwise. Used for the coverage
half of `Faithful` (issue #170).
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

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

private theorem ok_of_bind {α β : Type} {a : Except String α} {f : α → Except String β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem run_of_bind {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {w w' : σ} {y : β} (h : (a >>= f).run w = .ok (y, w')) :
    ∃ x m, a.run w = .ok (x, m) ∧ (f x).run m = .ok (y, w') := by
  change (a w >>= fun p => f p.1 p.2) = _ at h
  cases ran : a w with
  | error e => rw [ran] at h; cases h
  | ok p => rw [ran] at h; exact ⟨p.1, p.2, ran, h⟩

/-! ### The types of an obligation are plain -/

private theorem plain_of_read {α : Type} (leaf : Ty → Nat → Except String α)
    (record : String → List (String × α) → α) (table : String → Nat → Except String α)
    (scalars : ∀ ty i r, leaf ty i = .ok r → Plain ty) :
    ∀ (ty : Ty) (s : Nat) (r : α × Nat),
      (fromSlots leaf record table ty).run s = .ok r → Plain ty := by
  intro ty s r h
  match ty with
  | .i32 | .bool | .math | .outcome .. =>
    unfold fromSlots at h
    obtain ⟨_, _, first, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    cases read : leaf _ _ with
    | error e => rw [liftExcept.eq_def] at h; rw [read] at h; cases h
    | ok x => exact scalars _ _ _ read
  | .vector => unfold fromSlots at h; cases h
  | .table name capacity layout =>
    unfold fromSlots at h
    by_cases same : capacity = TableLayout.capacity
    · subst same; exact .table _ _
    · simp [same, StateT.run_bind] at h
      cases h
  | .record name fields =>
    unfold fromSlots at h
    by_cases empty : fields.isEmpty = true
    · simp [empty, StateT.run_bind] at h
      cases h
    simp only [empty, Bool.false_eq_true, ite_false] at h
    obtain ⟨xs, m, read, _⟩ := run_of_bind h
    refine .record _ _ (by cases fields <;> simp_all) ?_
    have list : ∀ (fs : List (String × Ty)), (∀ f ∈ fs, f ∈ fields) → ∀ s out,
        (fromSlots.readFields leaf record table fs).run s = .ok out → ∀ f ∈ fs, Plain f.2 := by
      intro fs
      induction fs with
      | nil => intro _ _ _ _ f member; cases member
      | cons g rest more =>
        intro inside s out ran f member
        obtain ⟨label, t⟩ := g
        rw [fromSlots.readFields] at ran
        obtain ⟨x, mid, first, others⟩ := run_of_bind ran
        obtain ⟨ys, last, next, _⟩ := run_of_bind others
        rcases List.mem_cons.mp member with rfl | member
        · have smaller := List.sizeOf_lt_of_mem (inside _ List.mem_cons_self)
          exact plain_of_read leaf record table scalars t s (x, mid) first
        · exact more (fun h m => inside h (List.mem_cons_of_mem _ m)) mid (ys, last) next f member
    exact list fields (fun _ m => m) s (xs, m) read
termination_by ty => sizeOf ty
decreasing_by
  simp only [Prod.mk.sizeOf_spec, Ty.record.sizeOf_spec] at smaller ⊢
  omega

private theorem plain_of_symbolic (ty : Ty) (s : Nat) (r : (Formula × Sym) × Nat)
    (h : ((semantics% symbolic) ty).run s = .ok r) : Plain ty := by
  rw [semantics_unfolded% symbolic] at h
  refine plain_of_read _ _ _ (fun ty i x read => ?_) ty s r h
  rw [semantics_unfolded% scalar] at read
  cases ty <;> first | exact .i32 | exact .bool | cases read

private theorem plain_of_run' (ty : Ty) (s : Nat) (r : Formula × Sym)
    (h : ((semantics% symbolic) ty).run' s = .ok r) : Plain ty := by
  change Prod.fst <$> ((semantics% symbolic) ty).run s = .ok r at h
  cases ran : ((semantics% symbolic) ty).run s with
  | error e => rw [ran] at h; cases h
  | ok out => exact plain_of_symbolic ty s out ran

private theorem plain_of_alternatives (output : Ty) (slot : Nat) (flow : Flow)
    (h : (semantics% alternatives) output slot = .ok flow) : PlainOutput output := by
  rw [semantics_unfolded% alternatives] at h
  cases output
  case outcome payload reasons =>
    obtain ⟨_, ran, _⟩ := ok_of_bind h
    exact plain_of_run' _ _ _ ran
  all_goals
    obtain ⟨_, ran, _⟩ := ok_of_bind h
    exact plain_of_run' _ _ _ ran

private theorem plain_of_params (params : List (Token × Ty)) :
    ∀ (s : Nat) out, (params.mapM fun (id, ty) => do
        return (Token.text id, ← (semantics% symbolic) ty)).run s = .ok out →
      ∀ p ∈ params, Plain p.2 := by
  induction params with
  | nil => intro _ _ _ p member; cases member
  | cons q rest ih =>
    intro s out ran p member
    rw [List.mapM_cons] at ran
    obtain ⟨x, mid, first, others⟩ := run_of_bind ran
    obtain ⟨ys, last, next, _⟩ := run_of_bind others
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨y, m, read, _⟩ := run_of_bind first
      exact plain_of_symbolic _ _ _ read
    · exact ih mid (ys, last) next p member

abbrev declOf (ctx : semantics% Context) : Decl Ty := (semantics% Context.decl) ctx

theorem plain_of_describe (ctx : semantics% Context) (w w' : semantics% Work)
    (model : Model) (h : ((semantics% describe) ctx).run w = .ok (model, w')) :
    (∀ p ∈ (declOf ctx).params, Plain p.2) ∧ PlainOutput (declOf ctx).output := by
  rw [semantics_unfolded% describe] at h
  obtain ⟨params, _, bound, h⟩ := run_of_bind h
  constructor
  · have ran : inputBindings (declOf ctx) (semantics% symbolic) = .ok params := by
      cases r : inputBindings (declOf ctx) (semantics% symbolic) with
      | error e => unfold declOf at r; rw [r] at bound; cases bound
      | ok a => unfold declOf at r; rw [r] at bound; cases bound; rfl
    unfold inputBindings at ran
    have whole : ∃ out, ((declOf ctx).params.mapM fun (id, ty) => do
        return (Token.text id, ← (semantics% symbolic) ty)).run 0 = .ok out := by
      cases r : ((declOf ctx).params.mapM fun (id, ty) => do
          return (Token.text id, ← (semantics% symbolic) ty)).run 0 with
      | ok out => exact ⟨out, rfl⟩
      | error e =>
        simp only [StateT.run'_eq, r] at ran
        cases ran
    obtain ⟨out, r⟩ := whole
    exact plain_of_params _ 0 out r
  · dsimp only at h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, _, h⟩ := run_of_bind h
    obtain ⟨_, _, left, _⟩ := run_of_bind h
    obtain ⟨flow, _, lifted, _⟩ := run_of_bind left
    cases r : (semantics% alternatives) (declOf ctx).output (declOf ctx).inputSlots with
    | error e => rw [r] at lifted; cases lifted
    | ok a => exact plain_of_alternatives _ _ _ r

private theorem forIn_keeps {α σ : Type} {body : α → σ → Except String (ForInStep σ)}
    {l : List α} {s out : σ} (h : forIn l s body = .ok out) (keeps : σ → Prop)
    (turn : ∀ x s step, body x s = .ok step → ∃ s', step = .yield s' ∧ (keeps s → keeps s')) :
    keeps s → keeps out := by
  induction l generalizing s with
  | nil => cases h; exact id
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := ok_of_bind h
    obtain ⟨s', rfl, kept⟩ := turn _ _ _ ran
    exact fun before => ih h (kept before)

private theorem named_ok {α : Type} {x : Except String α} {f : String → String} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

/-- Each obligation comes from one run of `describe`, which starts with no fault site. -/
theorem described (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, ∃ (ctx : semantics% Context) (w w' : semantics% Work) (model : Model),
      ((semantics% describe) ctx).run w = .ok (model, w') ∧ o.decl = declOf ctx ∧
        o.model = model.budgeted ∧
        (o.sites = if model.fits then (semantics% Work.sites) w'
          else #[Obligation.overBudgetSite]) ∧ (semantics% Work.sites) w = #[] := by
  unfold obligations at h
  obtain ⟨_, _, h⟩ := ok_of_bind h
  dsimp only at h
  obtain ⟨last, loop, h⟩ := ok_of_bind h
  have kept := forIn_keeps loop
    (fun s : List (String × Sym) × Array Obligation => ∀ o ∈ s.2.toList,
      ∃ (ctx : semantics% Context) (w w' : semantics% Work) (model : Model),
        ((semantics% describe) ctx).run w = .ok (model, w') ∧ o.decl = declOf ctx ∧
          o.model = model.budgeted ∧
          (o.sites = if model.fits then (semantics% Work.sites) w'
            else #[Obligation.overBudgetSite]) ∧ (semantics% Work.sites) w = #[]) ?turn
    (fun o member => by cases member)
  case turn =>
    intro d s step ran
    split at ran
    · obtain ⟨⟨trace, work⟩, _, ran⟩ := ok_of_bind ran
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := ok_of_bind ran
      split at ran
      rotate_left
      · obtain ⟨_, bad, _⟩ := ok_of_bind ran
        cases bad
      split at ran
      all_goals
        obtain ⟨v, value, ran⟩ := ok_of_bind ran
        split at ran
        · cases ran
          exact ⟨_, rfl, id⟩
        · obtain ⟨_, bad, _⟩ := ok_of_bind ran
          cases bad
    · obtain ⟨⟨model, work⟩, ran', ran⟩ := ok_of_bind ran
      cases ran
      refine ⟨_, rfl, fun before o member => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact before o member
      · exact ⟨_, _, _, _, named_ok ran', rfl, rfl, rfl, rfl⟩
  split at h
  · obtain ⟨_, bad, _⟩ := ok_of_bind h
    cases bad
  cases h
  exact kept

/-- The parameters and the result of an obligation have types that an assignment can hold. -/
theorem plain_obligations (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, (∀ p ∈ o.decl.params, Plain p.2) ∧ PlainOutput o.decl.output := by
  intro o member
  obtain ⟨ctx, w, w', model, ran, same, _⟩ := described f tasks h o member
  rw [same]
  exact plain_of_describe ctx w w' model ran

end Pendula.Proof
