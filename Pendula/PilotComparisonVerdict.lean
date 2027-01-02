import Pendula.PilotTheorems
import Pendula.PilotCommand
import Pendula.PilotReport

/-!
The final verdict of K/2's `diff` and `mutations`: a `proved` report means that
every function of the baseline has, under the same name and signature, a function
in the proposal that keeps its promises. The files that the official checker shares
are not changed: their private definitions are only named from here.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front Pendula.Snapshot Pendula.Proof.Comparison Pendula.PilotCommand
open Lean Elab Term Meta

/-- A private definition of `ComparisonCore.lean`. -/
local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

local elab "comparison_unfold% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ComparisonCore
    (`Pendula.Proof.Comparison ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

/-- What `proved` means for one function, between the old model and the new one. -/
def Preserved (mutation : Bool) (a b : Obligation) : Prop :=
  (∀ o, o = a ∨ o = b → o.model.InhabitedDomain ∧ o.model.Correct ∧ o.model.Defined) ∧
  (lostDomain a.model b.model).Empty ∧ (lostGuarantee a.model b.model).Empty ∧
  (mutation = true → (lostDomain b.model a.model).Empty ∧
    (lostGuarantee b.model a.model).Empty ∧
    ((comparison_private% differentBody) a.model b.model).Empty)

theorem pilotComparisonEvidence (remaining : IO.Ref Budget) (label : String) (q : Formula)
    (width : Nat) (e : Evidence) (out : Unit)
    (h : Returns (pilotEvidence pilotUnit remaining label q width e) out) : Established q e :=
  comparison_of_links Witness.witnessLink closureLink h

/-- Every result that this step can end with satisfies `P`. -/
private def Always {α : Type} (P : α → Prop) (x : Control α) : Prop :=
  ∀ r, Returns x r → P r

private theorem always_bind {α β : Type} {P : β → Prop} {a : Control α} {f : α → Control β}
    (each : ∀ x, Always P (f x)) : Always P (a >>= f) := by
  intro r h
  obtain ⟨x, _, h⟩ := Returns.of_bind h
  exact each x r h

private theorem always_pure {α : Type} {P : α → Prop} {r : α} (holds : P r) :
    Always P (pure r) := by
  intro _ h
  cases Returns.of_pure h
  exact holds

private theorem always_block {α : Type} {P : α → Prop} {tag detail : String} :
    Always P (block (α := α) tag detail) :=
  fun _ h => (Returns.of_throw h).elim

private theorem combine_eq_proved {a b : Verdict} (h : a.combine b = .proved) :
    a = .proved ∧ b = .proved := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem proved_evidence {check : Nat → Formula → Evidence → Control Unit}
    (sound : ∀ w q e out, Returns (check w q e) out → Established q e)
    (id : String) (a b : Obligation)
    (before after : UnitK) (q : Formula) (found : Evidence × Option String) (goal : Goal)
    (finding : Option Finding)
    (h : Returns ((comparison_private% evidence) check id a b before after q found) (goal, finding, .proved)) : q.Empty := by
  rw [(comparison_unfold% evidence)] at h
  dsimp only at h
  obtain ⟨answer, reason⟩ := found
  dsimp only at h
  cases answer with
  | unknown => cases Returns.of_pure h
  | closed w =>
    obtain ⟨_, checked, _⟩ := Returns.of_bind h
    exact sound _ _ _ _ checked
  | split tree w =>
    obtain ⟨_, checked, _⟩ := Returns.of_bind h
    exact sound _ _ _ _ checked
  | witness v =>
    obtain ⟨_, _, h⟩ := Returns.of_bind h
    dsimp only at h
    refine absurd rfl
      ((?never : Always (fun r : Goal × Option Finding × Verdict => r.2.2 ≠ .proved) _) _ h)
    repeat' first
      | exact always_block
      | (with_reducible refine always_bind fun _ => ?_)
      | (with_reducible refine always_pure (fun low => Verdict.noConfusion low))
      | split

/-- A loop that ends with `proved` had `proved` at every turn. -/
private theorem loop_proved {α σ : Type} {body : α → σ → Control (ForInStep σ)}
    {result : σ → Verdict} {Good : α → Prop}
    (turn : ∀ x s, Always (fun step => ∃ s', step = .yield s' ∧
      (result s' = .proved → result s = .proved ∧ Good x)) (body x s))
    (l : List α) (s out : σ) (h : Returns (forIn l s body) out) (proved : result out = .proved) :
    result s = .proved ∧ ∀ x ∈ l, Good x := by
  induction l generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact ⟨proved, by simp⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := Returns.of_bind h
    obtain ⟨s', rfl, kept⟩ := turn x s step ran
    obtain ⟨low, others⟩ := ih s' h
    obtain ⟨before, here⟩ := kept low
    refine ⟨before, fun y member => ?_⟩
    rcases List.mem_cons.mp member with rfl | tail
    · exact here
    · exact others y tail

private theorem checked_record {unit : UnitK} {o : Obligation} {r : Record}
    {check : Obligation → Record → Control Bool} {facts : FunctionReport}
    (h : Returns (confirmWith check unit o r) facts) : ∃ strict, Returns (check o r) strict := by
  unfold confirmWith at h
  split at h
  · exact (Returns.of_throw h).elim
  split at h
  all_goals first
    | (obtain ⟨_, _, h⟩ := Returns.of_bind h
       obtain ⟨strict, ran, _⟩ := Returns.of_bind h
       exact ⟨strict, ran⟩)
    | (obtain ⟨strict, ran, _⟩ := Returns.of_bind h
       exact ⟨strict, ran⟩)

/-- The three facts that the two versions must have before they are compared. -/
private theorem prerequisites {check : Obligation → Record → Control Bool}
    (sound : ∀ o r strict, Returns (check o r) strict →
      ∃ remaining, Returns (pilotCheck pilotUnit remaining o r) strict)
    (unit : UnitK) (o : Obligation) (facts : FunctionReport)
    (h : Returns (confirmWith check unit o
      (Search.recordWithReasons o).1) facts)
    (proved : (comparison_private% prerequisiteVerdict) (Search.recordWithReasons o).1 = .proved) :
    o.model.InhabitedDomain ∧ o.model.Correct ∧ o.model.Defined := by
  obtain ⟨strict, ran⟩ := checked_record h
  have known := pilotFacts o _ strict (sound _ _ _ ran)
  generalize (Search.recordWithReasons o).1 = r at proved known
  rw [(comparison_unfold% prerequisiteVerdict)] at proved
  cases d : r.domain <;> cases v : r.violation <;> cases u : r.undefinedPost <;>
    rw [d, v, u] at proved
  all_goals first
    | (cases proved; done)
    | (simp [Evidence.isClosed] at proved; done)
    | exact ⟨known.1 _ d, known.2.2.1 (by rw [v]; rfl), known.2.2.2.2.1 (by rw [u]; rfl)⟩

/-- A function with no refutation is not interrupted in silence: the answer comes from `check`. -/
private theorem checked_of_open {α : Type} {unchecked : Failure → α} {check : Control α} {value : α}
    (h : Returns (openAtLimit false unchecked check) value) : Returns check value := by
  obtain ⟨before, after, h⟩ := h
  refine ⟨before, after, ?_⟩
  change EST.bind check.run _ before = _ at h
  change check.run before = _
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok answer =>
      cases h
      exact first
    | error failure =>
      dsimp only at h
      split at h
      · rename_i both
        simp at both
      · cases h
  · cases h

private theorem ran_of_mapped {α : Type} {check : Control α} {value : α}
    (h : Returns (Except.ok (ε := Failure) <$> check) (Except.ok value)) : Returns check value := by
  obtain ⟨before, after, h⟩ := h
  refine ⟨before, after, ?_⟩
  change EST.bind check.run _ before = _ at h
  change check.run before = _
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok answer =>
      cases h
      exact first
    | error failure => cases h
  · cases h

private theorem proved_function {checkRecord : Obligation → Record → Control Bool}
    {checkEvidence : Nat → Formula → Evidence → Control Unit}
    (records : ∀ o r strict, Returns (checkRecord o r) strict →
      ∃ remaining, Returns (pilotCheck pilotUnit remaining o r) strict)
    (evidences : ∀ w q e out, Returns (checkEvidence w q e) out → Established q e)
    (a b : Obligation) (old current : UnitK) (mutation : Bool) (facts : FunctionReport)
    (h : Returns ((comparison_private% compareFunction) checkRecord checkEvidence
      a b old current mutation) facts) (proved : facts.verdict = .proved) :
    Preserved mutation a b := by
  rw [(comparison_unfold% compareFunction)] at h
  dsimp only at h
  obtain ⟨oldFacts, oldRan, h⟩ := Returns.of_bind h
  obtain ⟨newFacts, newRan, h⟩ := Returns.of_bind h
  split at h
  · rename_i short
    refine absurd proved
      ((?never : Always (fun f : FunctionReport => f.verdict ≠ .proved) _) _ h)
    have low : ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons a).1).combine
        ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons b).1) ≠ .proved := by
      intro same
      rw [same] at short
      exact Bool.noConfusion short
    repeat' first
      | exact always_block
      | (with_reducible refine always_bind fun _ => ?_)
      | (with_reducible refine always_pure low)
      | split
  rename_i both
  have status : ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons a).1).combine
      ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons b).1) = .proved := by
    revert both
    cases ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons a).1).combine
      ((comparison_private% prerequisiteVerdict) (Search.recordWithReasons b).1)
    all_goals intro both
    · rfl
    all_goals exact (both rfl).elim
  obtain ⟨oldOk, newOk⟩ := combine_eq_proved status
  have first := prerequisites records old a oldFacts oldRan oldOk
  rw [oldOk] at newRan
  have second := prerequisites records current b newFacts (checked_of_open newRan) newOk
  refine ⟨fun o which => which.elim (fun same => same ▸ first) (fun same => same ▸ second), ?_⟩
  split at h
  all_goals
    rename_i mode
    obtain ⟨state, loop, h⟩ := Returns.of_bind h
    replace proved : state.2.2.1 = .proved := by
      split at h
      all_goals
        cases Returns.of_pure h
        exact proved
    have all := (loop_proved (result := fun s => s.2.2.1)
      (Good := fun x : String × Formula => x.2.Empty) (fun x s => by
        split
        all_goals
          intro step ran
          obtain ⟨answered, asked, ran⟩ := Returns.of_bind ran
          cases answered with
          | error failure =>
            -- A comparison that a limit interrupted is open.
            dsimp only at ran
            repeat' split at ran
            all_goals
              cases Returns.of_pure ran
              refine ⟨_, rfl, fun low => ?_⟩
              obtain ⟨_, here⟩ := combine_eq_proved low
              cases here
          | ok answer =>
            obtain ⟨goal, finding, status⟩ := answer
            have kept : s.2.2.1.combine status = .proved →
                s.2.2.1 = .proved ∧ x.2.Empty := fun low => by
              obtain ⟨start, here⟩ := combine_eq_proved low
              subst here
              refine ⟨start, ?_⟩
              first
              | exact nomatch Returns.of_pure asked
              | rw [start] at asked
                have evaluated := ran_of_mapped (checked_of_open asked)
                split at evaluated <;> exact proved_evidence evidences _ _ _ _ _ _ _ _ _ evaluated
            dsimp only at ran
            repeat' split at ran
            all_goals
              cases Returns.of_pure ran
              exact ⟨_, rfl, kept⟩) _ _ _ loop proved).2
  · have one := all ("COMP-1", lostDomain a.model b.model) (by simp)
    have two := all ("COMP-2", lostGuarantee a.model b.model) (by simp)
    have three := all ("REVERSE-1", lostDomain b.model a.model) (by simp)
    have four := all ("REVERSE-2", lostGuarantee b.model a.model) (by simp)
    -- A comparison over the budget is a formula that is never empty.
    have five : ((comparison_private% differentBody) a.model b.model).Empty := by
      have compared := all ("BEHAVIOR", (comparison_private% comparedBody) a.model b.model) (by simp)
      rw [(comparison_unfold% comparedBody)] at compared
      dsimp only at compared
      split at compared
      · exact compared
      · exact Bool.noConfusion (compared [])
    exact ⟨one, two, fun _ => ⟨three, four, five⟩⟩
  · exact ⟨all ("COMP-1", lostDomain a.model b.model) (by simp),
      all ("COMP-2", lostGuarantee a.model b.model) (by simp), fun yes => absurd yes mode⟩

/-- A loop that adds one report for each element: every element has its report,
and every report has its element. -/
private theorem collected {α β : Type} {body : α → Array β → Control (ForInStep (Array β))}
    {Says : α → β → Prop}
    (turn : ∀ x done, Always (fun step => ∃ y, step = .yield (done.push y) ∧ Says x y) (body x done))
    (l : List α) (done out : Array β) (h : Returns (forIn l done body) out) :
    (∀ y ∈ done, y ∈ out) ∧ (∀ x ∈ l, ∃ y ∈ out, Says x y) ∧
      (∀ y ∈ out, y ∈ done ∨ ∃ x ∈ l, Says x y) := by
  induction l generalizing done with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact ⟨fun _ member => member, by simp, fun _ member => .inl member⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := Returns.of_bind h
    obtain ⟨y, rfl, said⟩ := turn x done step ran
    obtain ⟨kept, each, from_⟩ := ih (done.push y) h
    refine ⟨fun z member => kept z (Array.mem_push_of_mem _ member), ?_, ?_⟩
    · intro z member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨y, kept _ Array.mem_push_self, said⟩
      · exact each z tail
    · intro z member
      rcases from_ z member with old | ⟨w, inside, holds⟩
      · rcases Array.mem_push.mp old with before | rfl
        · exact .inl before
        · exact .inr ⟨x, by simp, said⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ inside, holds⟩

private theorem all_proved (reports : List FunctionReport) (start : Verdict)
    (h : reports.foldl (fun acc r => acc.combine r.verdict) start = .proved) :
    ∀ r ∈ reports, r.verdict = .proved := by
  suffices start = .proved ∧ ∀ r ∈ reports, r.verdict = .proved from this.2
  induction reports generalizing start with
  | nil => exact ⟨h, by simp⟩
  | cons x rest ih =>
    obtain ⟨both, others⟩ := ih (start.combine x.verdict) h
    obtain ⟨first, second⟩ := combine_eq_proved both
    exact ⟨first, List.forall_mem_cons.mpr ⟨second, others⟩⟩

private theorem of_lift_except {α : Type} {result : Except String α} {v : α}
    (h : Returns (liftM (IO.ofExcept result) : Control α) v) : result = .ok v := by
  obtain ⟨before, after, h⟩ := h
  cases result with
  | error e => cases h
  | ok x => cases h; rfl

private theorem of_lift_map {α β : Type} {action : IO α} {f : α → β} {v : β}
    (h : Returns (liftM (action >>= fun x => pure (f x)) : Control β) v) : ∃ x, v = f x := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind (EST.bind action fun x => EST.pure (f x)) (fun y => EST.pure (Except.ok y))
    before = _ at h
  unfold EST.bind at h
  cases first : action before with
  | ok x middle =>
    rw [first] at h
    cases h
    exact ⟨x, rfl⟩
  | error e middle =>
    rw [first] at h
    cases h

private theorem of_pilotChecks {checks : Checks}
    (h : Returns (liftM (pilotChecks pilotUnit) : Control Checks) checks) :
    (∀ o r strict, Returns (checks.1 o r) strict →
      ∃ remaining, Returns (pilotCheck pilotUnit remaining o r) strict) ∧
    (∀ w q e out, Returns (checks.2 w q e) out → Established q e) := by
  unfold pilotChecks at h
  obtain ⟨⟨run, met, last⟩, rfl⟩ := of_lift_map (action := (do
    return (← IO.mkRef pilotRunBudget, ← IO.mkRef [], ← IO.mkRef "") :
    IO (IO.Ref Budget × IO.Ref (List (String × String)) × IO.Ref String))) h
  refine ⟨fun o r strict ran => ?_, fun w q e out ran => ?_⟩
  · obtain ⟨_, _, ran⟩ := Returns.of_bind ran
    exact returns_budgeted (returns_naming ran)
  obtain ⟨_, _, ran⟩ := Returns.of_bind ran
  obtain ⟨remaining, ran⟩ := returns_budgeted (returns_naming ran)
  exact pilotComparisonEvidence _ _ _ _ _ _ ran

/-- What a `proved` report of `diff` or `mutations` means. -/
def PilotComparisonVerdict : Prop :=
  ∀ (old current : Frozen) (mutation : Bool) (report : Report),
    Returns (analyzeWith (pilotChecks pilotUnit) old current mutation) report →
    report.verdict = .proved →
    ∃ before after, obligations old = .ok before ∧ obligations current = .ok after ∧
      ∀ a ∈ before, ∃ b ∈ after, a.decl.name.text = b.decl.name.text ∧
        (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b

theorem pilotComparisonVerdict : PilotComparisonVerdict := by
  intro old current mutation report h proved
  unfold analyzeWith at h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  obtain ⟨original, listed, h⟩ := Returns.of_bind h
  split at h
  all_goals
  obtain ⟨proposed, read, h⟩ := Returns.of_bind h
  have known : proposed = [] ∨ obligations current = .ok proposed := by
    first
      | exact .inr (of_lift_except read)
      | exact .inl (Returns.of_pure read).symm
  obtain ⟨checks, made, h⟩ := Returns.of_bind h
  obtain ⟨records, evidences⟩ := of_pilotChecks made
  obtain ⟨checkRecord, checkEvidence⟩ := checks
  dsimp only at h
  obtain ⟨functions, loop, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  cases Returns.of_pure h
  have each := collected (Says := fun (a : Obligation) (facts : FunctionReport) =>
      facts.verdict = .proved → ∃ b ∈ proposed, a.decl.name.text = b.decl.name.text ∧
        (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b)
    (fun a done => by
      split
      · rename_i b found
        split
        · rename_i same
          intro step ran
          obtain ⟨facts, compared, ran⟩ := Returns.of_bind ran
          cases Returns.of_pure ran
          refine ⟨facts, rfl, fun low => ?_⟩
          have named := List.find?_some found
          exact ⟨b, List.mem_of_find?_eq_some found, (eq_of_beq named).symm, same,
            proved_function records evidences _ _ _ _ _ _ (checked_of_skip compared low) low⟩
        · intro step ran
          cases Returns.of_pure ran
          refine ⟨_, rfl, fun low => ?_⟩
          rw [(comparison_unfold% structural)] at low
          cases low
      · intro step ran
        cases Returns.of_pure ran
        refine ⟨_, rfl, fun low => ?_⟩
        rw [(comparison_unfold% structural)] at low
        cases low)
    original #[] functions loop
  obtain ⟨_, every, from_⟩ := each
  unfold Report.verdict at proved
  dsimp only at proved
  split at proved
  · cases proved
  rename_i nonempty
  have low := all_proved _ _ proved
  have matched : ∀ a ∈ original, ∃ b ∈ proposed, a.decl.name.text = b.decl.name.text ∧
      (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b := by
    intro a member
    obtain ⟨facts, inside, said⟩ := every a member
    exact said (low facts (by simpa using inside))
  refine ⟨original, proposed, of_lift_except listed, ?_, matched⟩
  rcases known with empty | read
  rotate_left
  · exact read
  exfalso
  apply nonempty
  cases inside : functions.toList with
  | nil => rfl
  | cons facts rest =>
    have member : facts ∈ functions := by
      rw [← Array.mem_toList_iff, inside]
      exact List.mem_cons_self
    rcases from_ facts member with old | ⟨a, inOriginal, _⟩
    · simp at old
    · obtain ⟨b, inProposed, _⟩ := matched a inOriginal
      rw [empty] at inProposed
      cases inProposed

/-- What `diff` and `mutations` return is the comparison of the snapshot that they
opened as the baseline, and the report names both versions. -/
theorem compareFilesWith_analyze {prepareChecks : IO Checks} {baseline proposal : System.FilePath}
    {mutation : Bool} {report : Report}
    (h : Returns (compareFilesWith prepareChecks baseline proposal mutation) report) :
    ∃ old current, Returns (liftM (reopen baseline)) old ∧
      Returns (analyzeWith prepareChecks old current mutation) report ∧
      report.baseline = some old ∧ report.current = current := by
  have named : ∀ old current found, Returns (analyzeWith prepareChecks old current mutation) found →
      found.baseline = some old ∧ found.current = current := by
    intro old current found ran
    have each : Always (fun r : Report => r.baseline = some old ∧ r.current = current)
        (analyzeWith prepareChecks old current mutation) := by
      unfold analyzeWith
      repeat' first
        | exact always_block
        | (with_reducible refine always_bind fun _ => ?_)
        | (with_reducible refine always_pure ⟨rfl, rfl⟩)
        | split
    exact each _ ran
  unfold compareFilesWith at h
  obtain ⟨old, opened, h⟩ := Returns.of_bind h
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := Returns.of_bind h
    split at h
    · obtain ⟨current, _, h⟩ := Returns.of_bind h
      obtain ⟨found, analyzed, h⟩ := Returns.of_bind h
      obtain ⟨_, _, h⟩ := Returns.of_bind h
      obtain ⟨_, _, h⟩ := Returns.of_bind h
      cases Returns.of_pure h
      exact ⟨old, current, opened, analyzed, named _ _ _ analyzed⟩
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (Returns.of_throw bad).elim
  · obtain ⟨current, _, h⟩ := Returns.of_bind h
    obtain ⟨found, analyzed, h⟩ := Returns.of_bind h
    obtain ⟨_, _, h⟩ := Returns.of_bind h
    obtain ⟨_, _, h⟩ := Returns.of_bind h
    cases Returns.of_pure h
    exact ⟨old, current, opened, analyzed, named _ _ _ analyzed⟩

/-- The promise made to the user by `diff` and `mutations`, from the two files: a
`proved` report means that every function of the baseline snapshot has, in the
proposal that the report describes, a function that keeps its promises. -/
theorem pilotCompared (baseline proposal : System.FilePath) (mutation : Bool) (report : Report)
    (h : Returns (compareFilesWith (pilotChecks pilotUnit) baseline proposal mutation) report)
    (proved : report.verdict = .proved) :
    ∃ old, Returns (liftM (reopen baseline)) old ∧ report.baseline = some old ∧
      ∃ before after, obligations old = .ok before ∧ obligations report.current = .ok after ∧
        ∀ a ∈ before, ∃ b ∈ after, a.decl.name.text = b.decl.name.text ∧
          (comparison_private% sameSignature) a.decl b.decl = true ∧ Preserved mutation a b := by
  obtain ⟨old, current, opened, analyzed, named, described⟩ := compareFilesWith_analyze h
  rw [described]
  exact ⟨old, opened, named, pilotComparisonVerdict old current mutation report analyzed proved⟩

end Pendula.Proof.Pilot
