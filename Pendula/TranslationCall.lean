import Pendula.TranslationClauses

/-!
The induction (`Simulates`) over a call: the translation of the callee's clauses and body does what
`invoke` does.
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

/-- `d` was read against `before`, the declarations before it in `declared`. -/
structure Callee (declared : Program) (before : Signature) (d : Decl Ty) : Prop where
  earlier : Linked before.program declared
  params : ∀ p ∈ d.params, Fine before.records p.2
  before_ : ∀ c ∈ d.clauses, c.pre = true →
    Typed ⟨before.program, before.records, before.tables, d.output, false⟩
      (d.params.map fun p => (p.1.text, p.2)) c.expr ∧ c.expr.ty = .bool
  body : Typed ⟨before.program, before.records, before.tables, d.output, true⟩
    (d.params.map fun p => (p.1.text, p.2)) d.body
  bodyTy : d.body.ty = d.output
  after : ∀ c ∈ d.clauses, c.pre = false →
    Typed ⟨before.program, before.records, before.tables, d.output, false⟩
      (("result", d.output) :: d.params.map fun p => (p.1.text, p.2)) c.expr ∧ c.expr.ty = .bool

/-- The declarations of `s` have fine types, and every function of `s.program` was read against an
earlier part of that program, and so on. -/
inductive Checked : Signature → Prop
  | mk {s : Signature} (facts : Facts s) (before : String → Signature)
      (each : ∀ name d, s.program.find? (·.name.text == name) = some d → d.constant = false →
        Callee s.program (before name) d)
      (deeper : ∀ name d, s.program.find? (·.name.text == name) = some d → d.constant = false →
        Checked ⟨(before name).program, (before name).records, (before name).tables, d.output,
          false⟩) : Checked s

/-- The arguments of a call give the callee its names. -/
private theorem params_env {v : Assignment} (params : List (Token × Ty)) {syms : List Sym}
    {found : List Value} (all : StandsAll v (params.map (·.2)) syms found) :
    Env v (params.map fun p => (p.1.text, p.2)) ((params.map (·.1.text)).zip syms)
      ((params.map (·.1.text)).zip found) := by
  induction params generalizing syms found with
  | nil => cases all; exact .nil
  | cons p rest ih =>
    cases all with
    | cons stands all => exact .cons stands (ih all)

/-- A step, then the arguments, then `a` one level below: what a call does. -/
private theorem Gives.called {α β : Type} (t : Token) {args : Nat → EvalM α} {u : α}
    {a : Nat → α → EvalM β} {x : β} {none_ : α → EvalM β} (first : Gives args u)
    (rest : Gives (fun below => a below u) x) :
    Gives (fun d => Pendula.Front.visit t >>= fun _ => args d >>= fun u =>
      match d with | 0 => none_ u | below + 1 => a below u) x := by
  obtain ⟨m, first⟩ := first
  obtain ⟨n, rest⟩ := rest
  obtain ⟨one, visited⟩ := Gives.visit t
  refine ⟨1 + m + n, fun depth fuel deep enough => ?_⟩
  cases depth with
  | zero => omega
  | succ below =>
    have step : (Pendula.Front.visit t).run fuel = .ok ((), fuel - 1) := by
      have some : ¬ fuel < 1 := by omega
      simp only [visit_run, some, ite_false]
    have two := first (below + 1) (fuel - 1) (by omega) (by omega)
    have three := rest below (fuel - 1 - m) (by omega) (by omega)
    show (Pendula.Front.visit t).run fuel >>= _ = _
    rw [step]
    show (args (below + 1)).run (fuel - 1) >>= _ = _
    rw [two]
    show (a below u).run (fuel - 1 - m) = _
    rw [three, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]

private theorem Fails.called {α β : Type} (t : Token) {args : Nat → EvalM α} {u : α}
    {a : Nat → α → EvalM β} {P : Issue → Prop} {none_ : α → EvalM β} (first : Gives args u)
    (rest : Fails (fun below => a below u) P) :
    Fails (fun d => Pendula.Front.visit t >>= fun _ => args d >>= fun u =>
      match d with | 0 => none_ u | below + 1 => a below u) P := by
  obtain ⟨m, first⟩ := first
  obtain ⟨n, rest⟩ := rest
  refine ⟨1 + m + n, fun depth fuel deep enough => ?_⟩
  cases depth with
  | zero => omega
  | succ below =>
    have step : (Pendula.Front.visit t).run fuel = .ok ((), fuel - 1) := by
      have some : ¬ fuel < 1 := by omega
      simp only [visit_run, some, ite_false]
    have two := first (below + 1) (fuel - 1) (by omega) (by omega)
    obtain ⟨e, three, holds⟩ := rest below (fuel - 1 - m) (by omega) (by omega)
    refine ⟨e, ?_, holds⟩
    show (Pendula.Front.visit t).run fuel >>= _ = _
    rw [step]
    show (args (below + 1)).run (fuel - 1) >>= _ = _
    rw [two]
    exact three

/-- What `implementation` translates: the body, then the postconditions, once the preconditions
have been read. -/
theorem implementation_sim {v : Assignment} {rt : Runtime} {depth : Nat}
    {ctx : semantics% Context} {d : Decl Ty} {values : Values} {w w' : semantics% Work} {out : Flow}
    (ih : ∀ below ≤ depth, ∀ s' : Signature, Checked s' → Simulates v rt s' below)
    (callee : (semantics% Context.decl) ctx = d)
    (names : Env v (d.params.map fun p => (p.1.text, p.2)) ((semantics% Context.locals) ctx) values)
    {declared : Program} {before : Signature}
    (checked : Checked ⟨before.program, before.records, before.tables, d.output, false⟩)
    (typed : Callee declared before d)
    (constants : Constants v before.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked before.program ((semantics% Context.program) ctx))
    (evaluated : Linked before.program rt.program)
    (run : (semantics% implementation) depth ctx w = .ok (out, w')) :
    Sim v true d.output (out.run v) (fun below =>
      tryCatch (evaluate rt below values d.body) (fun e =>
          if (rt.tableProfile && e.owner.isNone) = true then
            throw {e with owner := some d.name.text} else throw e) >>= fun result =>
        (d.clauses.filter (·.pre == false)).forM
            (checkOne rt below d.name d (("result", result) :: values) false) >>= fun _ =>
          pure result) := by
  obtain ⟨_, _, _, body, bodyTy, posts⟩ := typed
  have checkedBody : Checked ⟨before.program, before.records, before.tables, d.output, true⟩ := by
    cases checked with
    | mk facts earlier each deeper =>
      exact .mk ⟨facts.records, facts.tables, facts.program, facts.output⟩ earlier each deeper
  have isPost : d.clauses.filter (·.pre == false) = (semantics% post) d := by
    rw [(semantics_unfolded% post)]
    exact List.filter_congr fun c _ => by cases c.pre <;> rfl
  have member : ∀ c : Clause Ty, ∀ b : Bool, c ∈ d.clauses.filter (·.pre == b) →
      c ∈ d.clauses ∧ c.pre = b := fun c b h => by
    simpa only [List.mem_filter, beq_iff_eq] using h
  rw [isPost]
  cases depth with
  | zero => rw [(semantics_unfolded% implementation)] at run; cases run
  | succ depth =>
    rw [(semantics_unfolded% implementation)] at run
    dsimp only at run
    obtain ⟨result, m1, ran, run⟩ := started run
    rw [callee] at ran run
    have sim := ih depth (by omega) _ checkedBody _ _ _ _ _ _ _ body names constants
      translated evaluated ran
    rw [bodyTy] at sim
    have wrapped : Sim v true d.output (result.run v)
        (fun below => tryCatch (evaluate rt below values d.body)
          fun e => if (rt.tableProfile && e.owner.isNone) = true then
            throw {e with owner := some d.name.text} else throw e) := by
      cases exit : result.run v with
      | returned x =>
        rw [exit] at sim
        obtain ⟨value, gives, stands⟩ := sim
        exact ⟨value, gives.caught _, stands⟩
      | fault n =>
        rw [exit] at sim
        refine Fails.caught _ (fun _ e => ?_) sim
        split
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
      | outside => rw [exit] at sim; exact sim.elim
    refine Sim.seq wrapped (next_run v _ result _ _ _ run) (fun x value k k' z stands last => ?_)
    have bound : Env v (("result", d.output) :: d.params.map fun p => (p.1.text, p.2))
        (("result", x) :: (semantics% Context.locals) ctx)
        (("result", value) :: values) := .cons stands names
    refine clauses_sim (depth := depth) (s := ⟨before.program, before.records, before.tables, d.output, false⟩)
      (locals := ("result", d.output) :: d.params.map fun p => (p.1.text, p.2))
      (fun below lt => ih below (Nat.le_succ_of_le (Nat.le_of_lt lt)) _ checked) rfl
      ?locals ?constants ?translated evaluated (fun _ _ _ passed => ?passed)
      ((semantics% post) d) depth k k' z (Nat.le_refl _) (fun c h => ?typed) last
    case locals => exact bound
    case constants => exact constants
    case translated => exact translated
    case passed =>
      cases passed
      exact ⟨value, Gives.pure _, stands⟩
    case typed =>
      rw [← isPost] at h
      obtain ⟨listed, is⟩ := member c false h
      exact posts c listed is

/-- The translation of a called function does what `invoke` does on values that the arguments
stand for. -/
private theorem invoke_sim {v : Assignment} {rt : Runtime} {depth : Nat}
    {ctx : semantics% Context} {d : Decl Ty} {site : Token} {syms : List Sym}
    {found : List Value} {w w' : semantics% Work} {out : Flow}
    (ih : ∀ below ≤ depth, ∀ s' : Signature, Checked s' → Simulates v rt s' below)
    (callee : (semantics% Context.decl) ctx = d)
    (locals : (semantics% Context.locals) ctx = (d.params.map (·.1.text)).zip syms)
    (all : StandsAll v (d.params.map (·.2)) syms found)
    {declared : Program} {before : Signature}
    (checked : Checked ⟨before.program, before.records, before.tables, d.output, false⟩)
    (typed : Callee declared before d)
    (constants : Constants v before.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked before.program ((semantics% Context.program) ctx))
    (evaluated : Linked before.program rt.program)
    (h : (semantics% clauses) depth ctx ((semantics% pre) d) (some site)
      ((semantics% implementation) depth ctx) w = .ok (out, w')) :
    Sim v true d.output (out.run v) (fun below => invoke rt below site d found) := by
  have env := params_env d.params all
  obtain ⟨linked, fine, pres, body, bodyTy, posts⟩ := typed
  have names : Env v (d.params.map fun p => (p.1.text, p.2))
      ((semantics% Context.locals) ctx) ((d.params.map (·.1.text)).zip found) := by
    rw [locals]
    exact env
  have isPre : d.clauses.filter (·.pre == true) = (semantics% pre) d := by
    rw [(semantics_unfolded% pre)]
    exact List.filter_congr fun c _ => by cases c.pre <;> rfl
  have isPost : d.clauses.filter (·.pre == false) = (semantics% post) d := by
    rw [(semantics_unfolded% post)]
    exact List.filter_congr fun c _ => by cases c.pre <;> rfl
  have member : ∀ c : Clause Ty, ∀ b : Bool, c ∈ d.clauses.filter (·.pre == b) →
      c ∈ d.clauses ∧ c.pre = b := fun c b h => by
    simpa only [List.mem_filter, beq_iff_eq] using h
  -- A postcondition names its own clause, so the site of the call does not count.
  have siteless : ∀ below locals, checkOne rt below site d locals false =
      checkOne rt below d.name d locals false := fun below locals => by
    funext c
    simp only [checkOne, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [invoke.eq_def rt _ site d found, checkClauses_eq, isPre, isPost, siteless]
  refine clauses_sim (s := ⟨before.program, before.records, before.tables, d.output, false⟩)
    (fun below lt => ih below (Nat.le_of_lt lt) _ checked) rfl names constants translated
    evaluated (fun m m' u run => ?_) ((semantics% pre) d) depth w w' out (Nat.le_refl _)
    (fun c h => ?_) h
  rotate_left
  · rw [← isPre] at h
    obtain ⟨listed, is⟩ := member c true h
    exact pres c listed is
  have done := implementation_sim ih callee names checked
    ⟨linked, fine, pres, body, bodyTy, posts⟩ constants translated evaluated run
  rw [isPost] at done
  exact done

theorem call_sim {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
    {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token}
    {ty : Ty} {w w' : semantics% Work} {out : Flow}
    (ih : ∀ below ≤ depth, ∀ s' : Signature, Checked s' → Simulates v rt s' below)
    (checked : Checked s) (name : String) (args : List K)
    (typed : Typed s locals (.node t ty (.call name) args))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.call name) args) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.call name) args)) := by
  cases typed with
  | node shape _ children =>
    obtain ⟨d, found, calls, function, rfl, argTys⟩ := shape
    have typed : ∀ a ∈ args, Typed s locals a := by
      intro a member
      obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
      refine children (args[index], index) (List.mem_zipIdx_iff_getElem?.mpr ?_)
      exact List.getElem?_eq_getElem bound
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    rw [translated _ _ found] at h
    simp only [evaluate.eq_def rt _ values (.node t d.output (.call name) args),
      evaluated _ _ found, List.mapM_subtype, List.unattach_attach, calls]
    cases checked with
    | mk facts before each deeper =>
      have here := each _ _ found function
      rcases arguments_sim names constants translated evaluated args depth [] _ _ _
          (fun below lt => ih below (Nat.le_of_lt lt) s (.mk facts before each deeper)) typed h with
        ⟨syms, values', m1, m2, u, all, gives, done, same⟩ | ⟨site, faulted, fails⟩
      · rw [List.reverse_nil, List.nil_append] at done
        rw [same]
        rw [argTys] at all
        have sim : Sim v true d.output (u.run v) (fun below => invoke rt below t d values') := by
          refine invoke_sim (depth := depth) (d := d) (site := t) (found := values') ih
            ?callee ?locals all (deeper _ _ found function) here ?constants ?translated
            (fun n declared is => evaluated n declared (here.earlier n declared is)) done
          case callee => rfl
          case locals => rfl
          case constants =>
            exact fun n declared is constant =>
              constants n declared (here.earlier n declared is) constant
          case translated =>
            exact fun n declared is => translated n declared (here.earlier n declared is)
        cases exit : u.run v with
        | returned x =>
          rw [exit] at sim
          obtain ⟨value, ran, stands⟩ := sim
          exact ⟨value, Gives.called t gives ran, stands⟩
        | fault n =>
          rw [exit] at sim
          exact Fails.called t gives sim
        | outside => rw [exit] at sim; exact sim.elim
      · rw [faulted]
        rw [calls] at fails
        exact Sim.visit (ty := d.output) (exit := .fault site) fails.bind

end Pendula.Proof
