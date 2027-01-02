import Pendula.TranslationBacked
import Pendula.TranslationCovers
import Pendula.TranslationLoop
import Pendula.TranslationReaderChecked
import Pendula.TranslationReading
import Pendula.TranslationRoot
import Pendula.TranslationReduction
import Pendula.TranslationTypes

/-!
`Faithful` (issue #170): on each input, the models of an obligation do what the evaluator does.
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

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

private theorem env_zip {v : Assignment} {types : List (String × Ty)}
    {syms : List (String × Sym)} {values : Values} (env : Env v types syms values) :
    (types.map (·.1)).zip (values.map (·.2)) = values := by
  induction env with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem run_of_run' {σ α : Type} {x : StateT σ (Except String) α} {s : σ} {y : α}
    (h : x.run' s = .ok y) : ∃ t, x.run s = .ok (y, t) := by
  rw [StateT.run'_eq] at h
  cases r : x.run s with
  | error e => rw [r] at h; cases h
  | ok p =>
    rw [r] at h
    cases h
    exact ⟨p.2, rfl⟩

private theorem agrees (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) (o : Obligation) (member : o ∈ tasks)
    (built : o.notBuilt = false) (v : Assignment) (w : Witness) (read : inputs o.decl v = .ok w) :
    Agrees f.unit o v (w.inputs.map (·.2)) := by
  have validated : Reader.validate f = .ok () := by
    unfold obligations at h
    cases r : Reader.validate f with
    | ok u => rfl
    | error e => rw [r] at h; cases h
  obtain ⟨front, back, syms, before_, after_, model, split, isFunction, kept, ran, same, siteList,
    sites⟩ :=
    described_kept f tasks h o member
  have fits : model.fits = true := by
    cases r : model.fits with
    | true => rfl
    | false =>
      unfold Obligation.notBuilt at built
      rw [siteList, r] at built
      simp at built
  have whole : o.model = model := by
    rw [same]
    unfold Model.budgeted
    rw [fits]
    rfl
  have distinct := names_of_validate f validated
  obtain ⟨records, tables, declared⟩ := declared_of_validate f validated front o.decl back split
  have reversed : ∀ name, front.reverse.find? (·.name.text == name) =
      front.find? (·.name.text == name) := fun name => by
    refine find_reverse (·.name.text) name front ?_
    rw [split, List.map_append] at distinct
    exact (List.nodup_append.mp distinct).1
  have linked : Linked front.reverse f.unit.program := by
    intro name d found
    rw [reversed] at found
    rw [split, List.find?_append, found]
    rfl
  have scalar : ∀ d ∈ front, d.constant = true → d.output = .i32 ∨ d.output = .bool := by
    intro d inside constant
    obtain ⟨first, last, cut⟩ := List.append_of_mem inside
    obtain ⟨_, _, earlier⟩ := declared_of_validate f validated first d (last ++ o.decl :: back)
      (by rw [split, cut]; simp)
    exact (earlier.constant constant).2.2.2.2
  have constants : Constants v front.reverse syms (runtime f.unit).constants :=
    kept.constants reversed scalar v
  have checked := declared.checked
  have callee := declared.function isFunction
  have sims : ∀ below (s : Signature), Checked s → Simulates v (runtime f.unit) s below :=
    fun below s known => simulates v (runtime f.unit) below s known
  rw [semantics_unfolded% describe] at ran
  obtain ⟨params, _, bindings, ran⟩ := run_of_bind ran
  have symbolicBindings : inputBindings o.decl (semantics% symbolic) = .ok params := by
    cases r : inputBindings o.decl (semantics% symbolic) with
    | error e =>
      change (liftExcept (inputBindings o.decl (semantics% symbolic)) : StateT
        (semantics% Work) (Except String) _).run _ = _ at bindings
      rw [r] at bindings
      cases bindings
    | ok a =>
      change (liftExcept (inputBindings o.decl (semantics% symbolic)) : StateT
        (semantics% Work) (Except String) _).run _ = _ at bindings
      rw [r] at bindings
      cases bindings
      rfl
  dsimp only at ran
  obtain ⟨allowed, _, entryRun, ran⟩ := run_of_bind ran
  obtain ⟨body, _, bodyRun, ran⟩ := run_of_bind ran
  obtain ⟨left, _, leftRun, ran⟩ := run_of_bind ran
  obtain ⟨right, _, rightRun, ran⟩ := run_of_bind ran
  obtain ⟨_, _, _, ran⟩ := run_of_bind ran
  cases ran
  -- The reader of witnesses and the translation read the same slots.
  unfold inputs at read
  obtain ⟨values, concrete, made⟩ : ∃ values,
      inputBindings o.decl (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v)) = .ok values ∧ w = {inputs := values} := by
    cases r : inputBindings o.decl (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v)) with
    | error e => rw [r] at read; cases read
    | ok values => rw [r] at read; cases read; exact ⟨values, rfl, rfl⟩
  subst made
  unfold inputBindings at symbolicBindings concrete
  obtain ⟨_, symbolicRun⟩ := run_of_run' symbolicBindings
  obtain ⟨_, concreteRun⟩ := run_of_run' concrete
  have plain : (∀ p ∈ o.decl.params, Plain p.2) ∧ PlainOutput o.decl.output :=
    plain_obligations f tasks h o member
  obtain ⟨all, env, count, matched⟩ := read_params v o.decl.params plain.1 _ _ _ params values
    symbolicRun concreteRun
  have holds := all_bounds v params all
  have zipped : (o.decl.params.map (·.1.text)).zip (values.map (·.2)) = values := by
    have := env_zip env
    rwa [List.map_map] at this
  have locals : ((semantics% boundedBindings) params).2 =
      params.map fun (name, _, value) => (name, value) := by
    rw [semantics_unfolded% boundedBindings]
  rw [← locals] at env
  change Env v (parameterTypes o.decl) _ values at env
  -- The preconditions.
  have isPre : o.decl.clauses.filter (·.pre == true) = (semantics% pre) o.decl := by
    rw [(semantics_unfolded% pre)]
    exact List.filter_congr fun c _ => by cases c.pre <;> rfl
  have isPost : o.decl.clauses.filter (·.pre == false) = (semantics% post) o.decl := by
    rw [(semantics_unfolded% post)]
    exact List.filter_congr fun c _ => by cases c.pre <;> rfl
  have member' : ∀ c : Clause Ty, ∀ b : Bool, c ∈ o.decl.clauses.filter (·.pre == b) →
      c ∈ o.decl.clauses ∧ c.pre = b := fun c b h => by
    simpa only [List.mem_filter, beq_iff_eq] using h
  have judged := root_clauses (v := v) (rt := runtime f.unit)
    (ctx := (semantics% Context.mk) f.unit.program syms o.decl
      ((semantics% boundedBindings) params).2 none (!f.unit.tables.isEmpty))
    (s := ⟨front.reverse, records, tables, o.decl.output, false⟩) (locals := parameterTypes o.decl)
    (values := values) (d := o.decl) (pre := true) (result := .flag (.lit true))
    (depth := semantics% maxDepth)
    (fun below _ => sims below _ checked) rfl env constants linked linked
    ((semantics% pre) o.decl) _ _ _ allowed (Nat.le_refl _)
    (fun c inside => by
      rw [← isPre] at inside
      obtain ⟨listed, is⟩ := member' c true inside
      exact ⟨(callee.before_ c listed is).1, (callee.before_ c listed is).2, is⟩) entryRun
  -- A candidate result and its postconditions.
  have post : ∀ (right : Bool) (flow : Flow) (before after : semantics% Work),
      (do
        let choices ← liftExcept ((semantics% alternatives) o.decl.output
          (o.decl.inputSlots + if right then o.decl.resultSlots else 0))
        (semantics% next) choices fun x =>
          (semantics% clauses) (semantics% maxDepth)
            ((semantics% Context.mk) f.unit.program syms o.decl
              (("result", x) :: ((semantics% boundedBindings) params).2) none
              (!f.unit.tables.isEmpty)) ((semantics% post) o.decl) none
            (pure ((semantics% ret) x))).run before = .ok (flow, after) →
      ∀ result, candidate o.decl v right = .ok result → PayloadInRange o.decl v right →
        PostAgrees f.unit o.decl (values.map (·.2)) v result (flow.run v) := by
    intro side flow before after described result is inRange
    obtain ⟨choices, _, lifted, described⟩ := run_of_bind described
    have made : (semantics% alternatives) o.decl.output
        (o.decl.inputSlots + if side then o.decl.resultSlots else 0) = .ok choices := by
      cases r : (semantics% alternatives) o.decl.output
          (o.decl.inputSlots + if side then o.decl.resultSlots else 0) with
      | error e => rw [r] at lifted; cases lifted
      | ok a => rw [r] at lifted; cases lifted; rfl
    obtain ⟨x, returns, stands⟩ := read_candidate o.decl plain.2 declared.errors v side choices
      made result is inRange
    rcases next_run v _ choices _ _ _ described with ⟨y, _, _, u, got, clausesRun, agree⟩ | ⟨other, _⟩
    case inr => exact absurd returns (other x)
    rw [returns] at got
    cases got
    have typedResult : (evaluator_private% valueMatches) o.decl.output result = true := by
      rcases stands.typed with ⟨math, _⟩ | typed
      · have := plain.2
        rw [math] at this
        cases this
      · exact typed
    have bound' : Env v (("result", o.decl.output) :: parameterTypes o.decl)
        (("result", x) :: ((semantics% boundedBindings) params).2) (("result", result) :: values) :=
      .cons stands env
    have judged := root_clauses (v := v) (rt := runtime f.unit)
      (ctx := (semantics% Context.mk) f.unit.program syms o.decl
        (("result", x) :: ((semantics% boundedBindings) params).2) none
        (!f.unit.tables.isEmpty))
      (s := ⟨front.reverse, records, tables, o.decl.output, false⟩)
      (locals := ("result", o.decl.output) :: parameterTypes o.decl)
      (values := ("result", result) :: values) (d := o.decl) (pre := false) (result := x)
      (depth := semantics% maxDepth)
      (fun below _ => sims below _ checked) rfl bound' constants linked linked
      ((semantics% post) o.decl) _ _ _ u (Nat.le_refl _)
      (fun c inside => by
        rw [← isPost] at inside
        obtain ⟨listed, is⟩ := member' c false inside
        exact ⟨(callee.after c listed is).1, (callee.after c listed is).2, is⟩) clausesRun
    have reading : ∀ fuel, readPost f.unit o.decl (values.map (·.2)) result fuel =
        (((semantics% post) o.decl).forM
          (checkOne (runtime f.unit) fuel o.decl.name o.decl (("result", result) :: values)
            false)).run fuel := fun fuel => by
      unfold readPost Pendula.Proof.bound
      rw [checkClauses_eq, isPost, zipped]
    rw [agree]
    cases exit : u.run v with
    | returned y =>
      rw [exit] at judged
      obtain ⟨rfl, cost, gives⟩ := judged
      refine ⟨⟨cost, 0, ?_⟩, stands.denotes⟩
      rw [reading, gives cost cost (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self]
    | outside =>
      rw [exit] at judged
      obtain ⟨cost, fails⟩ := judged
      obtain ⟨e, failed, tag⟩ := fails cost cost (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨cost, e, by rw [reading]; exact failed, tag⟩
    | fault site =>
      rw [exit] at judged
      obtain ⟨cost, fails⟩ := judged
      obtain ⟨e, failed, limit, tag⟩ := fails cost cost (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨cost, e, by rw [reading]; exact failed, ?_, limit⟩
      rw [tag rfl]
      decide
  have reading : ∀ fuel, readPre f.unit o.decl (values.map (·.2)) fuel =
      (((semantics% pre) o.decl).forM
        (checkOne (runtime f.unit) fuel o.decl.name o.decl values true)).run fuel := fun fuel => by
    unfold readPre Pendula.Proof.bound
    rw [checkClauses_eq, isPre, zipped]
  have enters : (allowed.run v).accepted = true →
      Gives (fun below => ((semantics% pre) o.decl).forM
        (checkOne (runtime f.unit) below o.decl.name o.decl values true)) () := by
    intro accepted
    cases exit : allowed.run v with
    | returned y =>
      rw [exit] at judged
      exact judged.2
    | outside => rw [exit] at accepted; cases accepted
    | fault site => rw [exit] at accepted; cases accepted
  have entry : ∀ (flow : Flow), (flow = .restrict ((semantics% boundedBindings) params).1 allowed ∨
      flow = .branch ((semantics% boundedBindings) params).1 allowed (.stop .outside)) →
      flow.run v = allowed.run v := by
    rintro flow (rfl | rfl) <;> simp only [Flow.run, holds, ite_true]
  refine ⟨?typed, ?entry, ?body, ?left, ?right⟩
  case typed => exact ⟨by simpa using count, matched⟩
  case entry =>
    rw [whole]
    dsimp only
    rw [entry _ (by split <;> simp)]
    cases exit : allowed.run v with
    | returned y =>
      rw [exit] at judged
      obtain ⟨_, cost, gives⟩ := judged
      refine ⟨cost, 0, ?_⟩
      rw [reading, gives cost cost (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self]
    | outside =>
      rw [exit] at judged
      obtain ⟨cost, fails⟩ := judged
      obtain ⟨e, failed, tag⟩ := fails cost cost (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨cost, e, by rw [reading]; exact failed, tag⟩
    | fault site =>
      rw [exit] at judged
      obtain ⟨cost, fails⟩ := judged
      obtain ⟨e, failed, limit, tag⟩ := fails cost cost (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨cost, e, by rw [reading]; exact failed, ?_, limit⟩
      rw [tag rfl]
      decide
  case body =>
    rw [whole]
    dsimp only
    rw [entry _ (by split <;> simp)]
    intro accepted
    have sim := implementation_sim (v := v) (rt := runtime f.unit) (d := o.decl) (values := values)
      (ctx := (semantics% Context.mk) f.unit.program syms o.decl
        ((semantics% boundedBindings) params).2 none (!f.unit.tables.isEmpty))
      (before := ⟨front.reverse, records, tables, .bool, false⟩)
      (fun below _ s known => sims below s known) rfl env checked callee constants linked linked
      bodyRun
    have whole' : ∀ fuel, invoke (runtime f.unit) fuel o.decl.name o.decl (values.map (·.2)) =
        (((semantics% pre) o.decl).forM
          (checkOne (runtime f.unit) fuel o.decl.name o.decl values true) >>= fun _ =>
            tryCatch (evaluate (runtime f.unit) fuel values o.decl.body) (fun e =>
              if ((runtime f.unit).tableProfile && e.owner.isNone) = true then
                throw {e with owner := some o.decl.name.text} else throw e) >>= fun result =>
              (o.decl.clauses.filter (·.pre == false)).forM
                (checkOne (runtime f.unit) fuel o.decl.name o.decl (("result", result) :: values)
                  false) >>= fun _ => pure result) := fun fuel => by
      rw [invoke.eq_def]
      simp only [zipped, checkClauses_eq, isPre]
    have ran' : Sim v true o.decl.output (body.run v)
        (fun below => invoke (runtime f.unit) below o.decl.name o.decl (values.map (·.2))) := by
      cases exit : body.run v with
      | returned x =>
        rw [exit] at sim
        obtain ⟨value, gives, stands⟩ := sim
        refine ⟨value, ?_, stands⟩
        have both := (enters accepted).bind (f := fun below _ => _) gives
        simpa only [whole'] using both
      | fault site =>
        rw [exit] at sim
        have both := (enters accepted).fails (f := fun below _ => _) sim
        simpa only [Sim, whole'] using both
      | outside => rw [exit] at sim; exact sim.elim
    cases exit : body.run v with
    | returned x =>
      rw [exit] at ran'
      obtain ⟨value, ⟨cost, gives⟩, stands⟩ := ran'
      refine ⟨cost, value, 0, ?_, stands.denotes, ?_⟩
      · rw [gives cost cost (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self]
      · rcases stands.typed with ⟨math, _⟩ | typed
        · have := plain.2
          rw [math] at this
          cases this
        · exact typed
    | fault site =>
      rw [exit] at ran'
      obtain ⟨cost, fails⟩ := ran'
      obtain ⟨e, failed, limit, _⟩ := fails cost cost (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨cost, e, failed, limit⟩
    | outside => rw [exit] at ran'; exact ran'.elim
  case left =>
    rw [whole]
    intro _ result is inRange
    exact post false _ _ _ leftRun result is inRange
  case right =>
    rw [whole]
    intro _ result is inRange
    exact post true _ _ _ rightRun result is inRange

/-- The link between the program and its models, input by input. -/
theorem faithful : Faithful := by
  intro f tasks h o member built
  exact ⟨fun v w read => agrees f tasks h o member built v w read,
    covers f tasks h o member, backed f tasks h o member built⟩

/-- A strict model means a strict function. -/
theorem translation : Translation := translation_of_faithful faithful

end Pendula.Proof
