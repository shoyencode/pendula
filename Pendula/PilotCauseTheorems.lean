import Pendula.PilotCauses

/-!
The statements of `PilotCauses.lean`, proven. The official checker shares the code
that builds a report, so its file does not change: its private definitions are
named from here, as `PilotTheorems.lean` does.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front
open Lean Elab Term Meta

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

local elab "replay_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

/-! ### What the evaluator confirmed -/

private theorem token_of_beq {a b : Token} (h : (a == b) = true) : a = b := by
  cases a
  cases b
  change (_ && (_ && (_ && _))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem location_of_beq {a b : Option Token} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · exact congrArg some (token_of_beq h)

private theorem bind_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem mapError_ok {ε ε' α : Type} {a : Except ε α} {f : ε → ε'} {v : α}
    (h : a.mapError f = .ok v) : a = .ok v := by
  cases a with
  | error e => cases h
  | ok x => cases h; rfl

/-- `confirmFault` returns only for a fault that the evaluator did stop with. -/
private theorem confirmed_fault {α : Type} {o : Obligation} {out : Exit} {actual : Except Issue α}
    {cause : Issue} (h : (replay_private% confirmFault) o out actual = .ok cause) :
    ∃ observed, actual = .error observed ∧ SameFault observed cause := by
  rw [(replay_unfolded% confirmFault)] at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  rename_i expected _ _ observed
  split at h
  rotate_left
  · cases h
  rename_i same
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at same
  obtain ⟨⟨tag, place⟩, rest⟩ := same
  exact ⟨observed, rfl, tag.symm, (location_of_beq place).symm,
    rest.imp id fun ⟨owner, clause⟩ => ⟨owner.symm, (location_of_beq clause).symm⟩⟩

/-- The inputs read from an assignment show no result yet. -/
private theorem inputs_bare {d : Decl Ty} {v : Assignment} {w : Witness} (h : inputs d v = .ok w) :
    w.allowed = [] := by
  unfold inputs at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  rfl

/-! ### The invariant of a report -/

section

variable (C : Finding → Prop)

/-- Each diagnostic is an open goal or has its cause, and `refuted` comes with a cause. -/
private def Backed (diagnostics : List Finding) (verdict : Verdict) : Prop :=
  (∀ f ∈ diagnostics, f.issue.tag = "OPEN" ∨ C f) ∧
    (verdict = .refuted → ∃ f ∈ diagnostics, C f)

private def Sound (x : Except String FunctionReport) : Prop :=
  ∀ facts, x = .ok facts → Backed C facts.diagnostics facts.verdict

variable {C}

/-- A finding with a cause backs any verdict. -/
private theorem caused {diagnostics : Array Finding} {f : Finding} (verdict : Verdict)
    (all : ∀ x ∈ diagnostics.toList, x.issue.tag = "OPEN" ∨ C x) (cause : C f) :
    Backed C (diagnostics.push f).toList verdict := by
  refine ⟨fun x member => ?_, fun _ => ⟨f, by simp, cause⟩⟩
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at member
  rcases member with old | rfl
  · exact all x old
  · exact .inr cause

/-- One more diagnostic, open or with its cause, keeps what was already backed. -/
private theorem pushed {diagnostics : Array Finding} {f : Finding} {verdict : Verdict}
    (old : Backed C diagnostics.toList verdict) (new : f.issue.tag = "OPEN" ∨ C f) :
    Backed C (diagnostics.push f).toList verdict := by
  refine ⟨fun x member => ?_, fun refuted => ?_⟩
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with before | rfl
    · exact old.1 x before
    · exact new
  · obtain ⟨x, member, cause⟩ := old.2 refuted
    exact ⟨x, by simp [member], cause⟩

private theorem open_goal (d : Decl Ty) (key : String) (goal : Formula) (width : Nat) :
    (openGoal d key goal width).issue.tag = "OPEN" := by
  unfold openGoal clauseFinding functionFinding
  dsimp only
  split <;> rfl

private theorem loop_backed {α : Type} {verdict : Verdict}
    {body : α → Array Finding → Except String (ForInStep (Array Finding))}
    (keeps : ∀ x diagnostics step, Backed C diagnostics.toList verdict →
      body x diagnostics = .ok step → ∃ next, step = .yield next ∧ Backed C next.toList verdict)
    (items : List α) (diagnostics out : Array Finding)
    (start : Backed C diagnostics.toList verdict) (h : forIn items diagnostics body = .ok out) :
    Backed C out.toList verdict := by
  induction items generalizing diagnostics with
  | nil => cases h; exact start
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := bind_ok h
    obtain ⟨next, rfl, backed⟩ := keeps _ _ _ start ran
    exact ih next backed h

end

/-! ### The report of one function -/

private theorem sound_of_explain (unit : UnitK) (o : Obligation) (r : Record) (strict : Bool) :
    Sound (Cause unit r.name o.decl r) ((replay_private% explain) unit o r strict) := by
  rw [(replay_unfolded% explain)]
  extract_lets +onlyGivenNames d diagnostics0 verdict0 domain0 sample0 status uniqueness result refutedVerdict tag afterDomain
  -- After the domain: the violation, then the two other claims, then the goals.
  have rest : ∀ u diagnostics verdict domain sample,
      Backed (Cause unit r.name o.decl r) diagnostics.toList verdict →
      Sound (Cause unit r.name o.decl r) (afterDomain u diagnostics verdict domain sample) := by
    intro u diagnostics verdict domain sample backed
    dsimp -zeta only [afterDomain]
    extract_lets +onlyGivenNames goals0 afterUnique afterPost afterViolation
    have uniqueDone : ∀ (u : Unit) (diagnostics : Array Finding) (verdict : Verdict),
        Backed (Cause unit r.name o.decl r) diagnostics.toList verdict →
        Sound (Cause unit r.name o.decl r) (afterUnique u diagnostics verdict) := by
      intro u diagnostics verdict backed
      dsimp -zeta only [afterUnique]
      extract_lets +onlyGivenNames report
      have goalsDone : ∀ u goals, Sound (Cause unit r.name o.decl r) (report u goals) := by
        intro u goals facts h
        dsimp only [report] at h
        obtain ⟨out, loop, h⟩ := bind_ok h
        cases h
        rw [← Array.forIn_toList] at loop
        refine loop_backed (fun g current step now ran => ?_) _ _ _ backed loop
        split at ran
        · cases ran
          exact ⟨_, rfl, pushed now (.inl (open_goal ..))⟩
        · cases ran
          exact ⟨_, rfl, now⟩
      split
      · exact goalsDone () _
      · exact goalsDone () _
    have postDone : ∀ (u : Unit) (diagnostics : Array Finding) (verdict : Verdict),
        Backed (Cause unit r.name o.decl r) diagnostics.toList verdict →
        Sound (Cause unit r.name o.decl r) (afterPost u diagnostics verdict) := by
      intro u diagnostics verdict backed
      dsimp -zeta only [afterPost]
      split
      rotate_left
      · exact uniqueDone () _ _ backed
      rename_i v claimed
      intro facts h
      obtain ⟨w, shown, h⟩ := bind_ok h
      obtain ⟨a, _, h⟩ := bind_ok h
      obtain ⟨b, _, h⟩ := bind_ok h
      obtain ⟨_, first, h⟩ := bind_ok h
      obtain ⟨_, second, h⟩ := bind_ok h
      dsimp only at h
      split at h
      · cases h
      rename_i differ
      refine uniqueDone () _ _ (caused _ backed.1 ?_) facts h
      exact .inr (.inr (.inl ⟨rfl, rfl, v, _, a, b, claimed, rfl, ⟨w, shown, rfl⟩, rfl,
        mapError_ok first, mapError_ok second, by simpa using differ⟩))
    have violationDone : ∀ (u : Unit) (diagnostics : Array Finding) (verdict : Verdict),
        Backed (Cause unit r.name o.decl r) diagnostics.toList verdict →
        Sound (Cause unit r.name o.decl r) (afterViolation u diagnostics verdict) := by
      intro u diagnostics verdict backed
      dsimp -zeta only [afterViolation]
      split
      rotate_left
      · exact postDone () _ _ backed
      rename_i v claimed
      intro facts h
      obtain ⟨w, shown, h⟩ := bind_ok h
      obtain ⟨y, _, h⟩ := bind_ok h
      obtain ⟨cause, fault, h⟩ := bind_ok h
      obtain ⟨observed, ran, same⟩ := confirmed_fault fault
      refine postDone () _ _ (caused _ backed.1 ?_) facts h
      exact .inr (.inl ⟨rfl, v, _, y, cause, observed, claimed, rfl, ⟨w, shown, rfl⟩, rfl,
        ran, same, rfl⟩)
    split
    rotate_left
    · exact violationDone () _ _ backed
    rename_i v claimed
    intro facts h
    obtain ⟨w, shown, h⟩ := bind_ok h
    extract_lets +onlyGivenNames entry failure at h
    obtain ⟨cause, fault, h⟩ := bind_ok h
    obtain ⟨observed, ran, same⟩ := confirmed_fault fault
    extract_lets +onlyGivenNames issue finding finish at h
    have named : finding.issue = cause ∨ finding.issue = {cause with tag := "UNDEFINED_PRE"} := by
      dsimp only [finding, issue]
      split
      · exact .inr rfl
      · exact .inl rfl
    -- The finding of the execution, whatever the alternative added to it.
    have execution : ∀ f : Finding, f.obligation = some "execution" → f.issue = finding.issue →
        ∀ shownTo : Witness, f.witness = some shownTo → shownTo.inputs = w.inputs →
        (∀ y ∈ shownTo.allowed, unit.checkCandidate o.decl shownTo.args (some y) = .ok ()) →
        Cause unit r.name o.decl r f := by
      intro f obligation same_issue shownTo witness inputs_same allowed
      have args : shownTo.args = w.args := by simp [Witness.args, inputs_same]
      exact .inl ⟨obligation, v, shownTo, cause, observed, claimed, witness,
        ⟨w, shown, inputs_same.symm⟩, args ▸ ran, same, same_issue ▸ named, allowed⟩
    have finished : ∀ u diagnostics (f : Finding),
        (∀ x ∈ diagnostics.toList, x.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r x) →
        Cause unit r.name o.decl r f →
        Sound (Cause unit r.name o.decl r) (finish u diagnostics f) := by
      intro u diagnostics f all cause
      dsimp -zeta only [finish]
      exact violationDone () _ _ (caused _ all cause)
    have bare := inputs_bare shown
    have unchanged : ∀ y ∈ w.allowed, unit.checkCandidate o.decl w.args (some y) = .ok () := by
      simp [bare]
    split at h
    · obtain ⟨y, _, h⟩ := bind_ok h
      obtain ⟨_, allowed, h⟩ := bind_ok h
      extract_lets +onlyGivenNames better at h
      refine finished () _ _ backed.1 (execution better rfl rfl _ rfl rfl ?_) facts h
      intro z member
      cases List.mem_singleton.mp member
      exact mapError_ok allowed
    · rename_i weights alternative
      extract_lets +onlyGivenNames more at h
      refine finished () _ _ (caused (C := Cause unit r.name o.decl r) verdict backed.1 ?_).1
        (execution finding rfl rfl w rfl rfl unchanged) facts h
      refine .inr (.inr (.inr (.inr ⟨rfl, v, w, _, claimed, alternative, rfl, rfl,
        ⟨w, shown, rfl⟩, ?_⟩)))
      change (tag = "CONTRADICTORY_POST" ∧ _) ∨ tag = "NO_RESULT"
      dsimp only [tag]
      split
      · rename_i closed
        exact .inl ⟨rfl, by rw [closed]; rfl⟩
      · exact .inr rfl
    · extract_lets +onlyGivenNames better at h
      exact finished () _ _ backed.1 (execution better rfl rfl w rfl rfl unchanged) facts h
    · extract_lets +onlyGivenNames better at h
      exact finished () _ _ backed.1 (execution better rfl rfl w rfl rfl unchanged) facts h
    · exact finished () _ _ backed.1 (execution finding rfl rfl w rfl rfl unchanged) facts h
  -- The domain itself.
  have start : ∀ f ∈ diagnostics0.toList, f.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r f := by
    simp [diagnostics0]
  have quiet : verdict0 = .refuted → False := by
    dsimp only [verdict0]
    split <;> exact fun h => by cases h
  split
  · intro facts h
    obtain ⟨w, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact rest () _ _ _ _ ⟨start, fun h => (quiet h).elim⟩ facts h
  · rename_i weights claimed
    extract_lets +onlyGivenNames refuted empty
    refine rest () _ _ _ _ (caused _ start ?_)
    exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, by rw [claimed]; rfl⟩)))
  · exact rest () _ _ _ _ ⟨start, fun h => (quiet h).elim⟩
  · exact rest () _ _ _ _ ⟨start, fun h => (quiet h).elim⟩

/-! ### Back to the record of the certificate -/

private theorem witness_of_reported {e : Evidence} {v : Assignment}
    (h : e.reported = .witness v) : e = .witness v := by
  cases e <;> first | exact h | cases h

private theorem closed_of_reported (e : Evidence) : e.reported.isClosed = e.isClosed := by
  cases e <;> rfl

private theorem cause_of_reported {unit : UnitK} {name : String} {d : Decl Ty} {r : Record}
    {f : Finding} (h : Cause unit name d r.reported f) : Cause unit name d r f := by
  rcases h with h | h | h | h | h
  · obtain ⟨a, v, w, cause, observed, claimed, rest⟩ := h
    exact .inl ⟨a, v, w, cause, observed, witness_of_reported claimed, rest⟩
  · obtain ⟨a, v, w, y, cause, observed, claimed, rest⟩ := h
    exact .inr (.inl ⟨a, v, w, y, cause, observed, witness_of_reported claimed, rest⟩)
  · obtain ⟨a, b, v, w, x, y, claimed, rest⟩ := h
    exact .inr (.inr (.inl ⟨a, b, v, w, x, y, witness_of_reported claimed, rest⟩))
  · obtain ⟨a, b, c, closed⟩ := h
    exact .inr (.inr (.inr (.inl ⟨a, b, c, closed_of_reported r.domain ▸ closed⟩)))
  · obtain ⟨a, v, w, e, claimed, alternative, closed, witness, shows_, tag⟩ := h
    obtain ⟨original, there, same⟩ := Option.map_eq_some_iff.mp alternative
    subst same
    refine .inr (.inr (.inr (.inr ⟨a, v, w, original, witness_of_reported claimed, there,
      closed_of_reported original ▸ closed, witness, shows_, ?_⟩)))
    exact tag.imp (fun ⟨t, post⟩ => ⟨t, closed_of_reported r.undefinedPost ▸ post⟩) id

theorem functionCauses : FunctionCauses := by
  intro check unit o r facts h
  unfold confirmWith at h
  have rest : ∀ strict,
      Returns (match (replay_private% explain) unit o r.reported strict with
        | .error reason => block "EVALUATOR_DISAGREEMENT" s!"{r.name}: {reason}"
        | .ok facts => pure facts) facts →
      (∀ f ∈ facts.diagnostics, f.issue.tag = "OPEN" ∨ Cause unit r.name o.decl r f) ∧
      (facts.verdict = .refuted → ∃ f ∈ facts.diagnostics, Cause unit r.name o.decl r f) := by
    intro strict done
    split at done
    · exact (Returns.of_throw done).elim
    rename_i answered
    cases Returns.of_pure done
    obtain ⟨all, some_⟩ := sound_of_explain unit o r.reported strict _ answered
    refine ⟨fun f member => (all f member).imp id cause_of_reported, fun refuted => ?_⟩
    obtain ⟨f, member, cause⟩ := some_ refuted
    exact ⟨f, member, cause_of_reported cause⟩
  split at h
  · exact (Returns.of_throw h).elim
  split at h
  · obtain ⟨_, _, h⟩ := Returns.of_bind h
    obtain ⟨strict, _, h⟩ := Returns.of_bind h
    exact rest strict h
  · obtain ⟨strict, _, h⟩ := Returns.of_bind h
    exact rest strict h

/-! ### The whole report -/

/-- A report of the loop of `replayWith`: a function that was checked, or one left unchecked. -/
private def Listed (check : Obligation → Record → Control Bool) (unit : UnitK)
    (tasks : List Obligation) (records : List Record) (facts : FunctionReport) : Prop :=
  (facts.goals = [] ∧ facts.verdict = .indeterminate) ∨
    ∃ o ∈ tasks, ∃ r ∈ records, r.name = o.decl.name.text ∧
      Returns (confirmWith check unit o r) facts

private theorem skipped {d : Decl Ty} {check : Control FunctionReport} {facts : FunctionReport}
    (h : Returns (skipLimited d check) facts) :
    (facts.goals = [] ∧ facts.verdict = .indeterminate) ∨ Returns check facts := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind check.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok value =>
      cases h
      exact .inr ⟨before, _, first⟩
    | error failure =>
      dsimp only at h
      split at h
      · cases h
        exact .inl ⟨rfl, rfl⟩
      · cases h
  · cases h

private theorem listed_loop {check : Obligation → Record → Control Bool} {unit : UnitK}
    {allTasks : List Obligation} {allRecords : List Record}
    (tasks : List Obligation) (records : List Record) (done : Array FunctionReport)
    {out : Array FunctionReport × List Record}
    (some_tasks : ∀ o ∈ tasks, o ∈ allTasks) (some_records : ∀ r ∈ records, r ∈ allRecords)
    (aligned : records.map (·.name) = tasks.map (·.decl.name.text))
    (start : ∀ facts ∈ done, Listed check unit allTasks allRecords facts)
    (h : Returns (ForIn.forIn tasks (done, records) fun o state =>
      match Std.Stream.next? state.2 with
      | none => pure (ForInStep.done (state.1, state.2))
      | some (r, rest) => do
        let facts ← skipLimited o.decl (confirmWith check unit o r)
        pure (ForInStep.yield (state.1.push facts, rest))) out) :
    ∀ facts ∈ out.1, Listed check unit allTasks allRecords facts := by
  induction tasks generalizing records done with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact start
  | cons o others ih =>
    cases records with
    | nil => simp at aligned
    | cons r rest =>
      rw [List.forIn_cons] at h
      obtain ⟨step, first, h⟩ := Returns.of_bind h
      change Returns (skipLimited o.decl (confirmWith check unit o r) >>= fun facts =>
        pure (ForInStep.yield (done.push facts, rest))) step at first
      obtain ⟨facts, ran, first⟩ := Returns.of_bind first
      cases Returns.of_pure first
      simp only [List.map_cons, List.cons.injEq] at aligned
      refine ih rest (done.push facts) (fun x member => some_tasks x (.tail _ member))
        (fun x member => some_records x (.tail _ member)) aligned.2 (fun x member => ?_) h
      rcases Array.mem_push.mp member with old | rfl
      · exact start x old
      · exact (skipped ran).imp id fun checked =>
          ⟨o, some_tasks o (.head _), r, some_records r (.head _), aligned.1, checked⟩

private theorem some_refuted (reports : List FunctionReport) (start : Verdict)
    (h : reports.foldl (fun acc r => acc.combine r.verdict) start = .refuted) :
    start = .refuted ∨ ∃ r ∈ reports, r.verdict = .refuted := by
  induction reports generalizing start with
  | nil => exact .inl h
  | cons first rest ih =>
    rcases ih _ h with early | ⟨r, member, refuted⟩
    · have split_ : ∀ a b : Verdict, a.combine b = .refuted → a = .refuted ∨ b = .refuted := by
        intro a b
        cases a <;> cases b <;> intro h <;> first | exact .inl rfl | exact .inr rfl | cases h
      exact (split_ _ _ early).imp id fun here => ⟨first, .head _, here⟩
    · exact .inr ⟨r, .tail _ member, refuted⟩

private theorem except_of_lift {α : Type} {result : Except String α} {v : α}
    (h : Returns (liftM (IO.ofExcept result) : Control α) v) : result = .ok v := by
  obtain ⟨before, after, h⟩ := h
  cases result with
  | error e => cases h
  | ok x => cases h; rfl

theorem reportCauses : ReportCauses := by
  intro prepare f cert report h
  unfold replayWith at h
  dsimp only at h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨subject, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  obtain ⟨tasks, listed, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (Returns.of_throw bad).elim
  rename_i names
  obtain ⟨check, _, h⟩ := Returns.of_bind h
  obtain ⟨state, loop, h⟩ := Returns.of_bind h
  cases Returns.of_pure h
  have all := listed_loop tasks cert.records #[] (allTasks := tasks) (allRecords := cert.records)
    (fun _ member => member) (fun _ member => member) (eq_of_beq names).symm (by simp) loop
  have caused : ∀ fn ∈ state.1.toList, ∀ x ∈ fn.diagnostics,
      x.issue.tag = "OPEN" ∨ (fn.goals = [] ∧ fn.verdict = .indeterminate) ∨
        CausedBy f cert tasks x := by
    intro fn member x found
    rcases all fn (by simpa using member) with unchecked | ⟨o, here, r, there, name, ran⟩
    · exact .inr (.inl unchecked)
    · refine ((functionCauses _ _ _ _ _ ran).1 x found).imp id fun cause => .inr ?_
      exact ⟨o, here, r, there, name, name ▸ cause⟩
  refine ⟨tasks, except_of_lift listed, caused, fun refuted => ?_⟩
  unfold Report.verdict at refuted
  split at refuted
  · cases refuted
  rcases some_refuted _ _ refuted with bad | ⟨fn, member, here⟩
  · cases bad
  rcases all fn (by simpa using member) with ⟨_, open_⟩ | ⟨o, there, r, record, name, ran⟩
  · rw [open_] at here
    cases here
  · obtain ⟨x, found, cause⟩ := (functionCauses _ _ _ _ _ ran).2 here
    refine ⟨x, ?_, o, there, r, record, name, name ▸ cause⟩
    exact List.mem_flatMap.mpr ⟨fn, member, found⟩

theorem verifyCauses : VerifyCauses := by
  intro prepare pkg cert root report h refuted
  obtain ⟨f, c, _, replayed, described⟩ := verifyWith_replay h
  obtain ⟨tasks, listed, _, some_⟩ := reportCauses prepare f c report replayed
  rw [described]
  exact ⟨c, tasks, listed, some_ refuted⟩

/-! ### K/2's claims that something is empty -/

/-- K/2 returns on a record with an alternative only if the goal of that alternative exists. -/
private theorem alternative_goal {o : Obligation} {r : Record} {strict : Bool}
    {remaining : IO.Ref Budget} (h : Returns (pilotCheck pilotUnit remaining o r) strict)
    {v : Assignment} (violated : r.violation = .witness v) {e : Evidence}
    (given : r.alternative = some e) : ∃ q, o.alternative r.violation = some q := by
  cases shape : o.alternative r.violation with
  | some q => exact ⟨q, rfl⟩
  | none =>
    exfalso
    unfold pilotCheck at h
    dsimp only at h
    split at h
    · cases hd : r.domain <;> rw [hd] at h <;> dsimp only at h <;>
        first | exact not_block_of (Returns.of_bind h).choose_spec.1 | skip
      rw [violated] at h
      exact not_block_of (Returns.of_bind h).choose_spec.1
    · split at h
      rotate_left
      · obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact not_block_of bad
      obtain ⟨_, _, h⟩ := Returns.of_bind h
      rw [shape, given] at h
      dsimp only at h
      obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact Returns.of_throw bad
where
  not_block_of {α : Type} {tag detail : String} {value : α}
      (h : Returns (block (α := α) tag detail) value) : False :=
    Returns.of_throw h

theorem pilotEmptyCauses : PilotEmptyCauses := by
  intro o r strict ⟨remaining, h⟩ f
  obtain ⟨_, domain, _, _, _, _, _, _, alternative⟩ :=
    pilotFacts o r strict ⟨remaining, h⟩
  refine ⟨fun cause => domain cause.2.2.2, fun cause => ?_⟩
  obtain ⟨_, v, _, e, violated, given, closed, _⟩ := cause
  obtain ⟨q, goal⟩ := alternative_goal h violated given
  exact ⟨q, goal, (alternative q e goal given).empty closed⟩

end Pendula.Proof.Pilot
