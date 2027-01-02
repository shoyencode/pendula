import Pendula.ComparisonCauses
import Pendula.PilotCauseTheorems

/-!
`ComparedFunctionCauses`, proven. The private definitions of the shared comparison
are named from here, so that its file does not change.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

local elab "comparison_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ComparisonCore
    (`Pendula.Proof.Comparison ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof.Comparison

open Pendula.Front Pendula.Proof Pendula.Proof.Pilot

private theorem not_block {α : Type} {tag detail : String} {value : α} :
    ¬Returns (block tag detail : Control α) value := fun h => by
  unfold block at h
  exact Returns.of_throw h

/-! ### One comparison -/

/-- What one comparison answers: a finding that shows inputs says something true of them, and
`refuted` comes with such a finding. -/
private def Answer (says : Finding → Prop) (r : Goal × Option Finding × Verdict) : Prop :=
  (∀ f, r.2.1 = some f → f.witness = none ∨ says f) ∧
    (r.2.2 = .refuted → ∃ f, r.2.1 = some f ∧ says f)

private theorem evidence_answer {check : Nat → Formula → Evidence → Control Unit} {id : String}
    {a b : Obligation} {before after : UnitK} {q : Formula} {found : Evidence × Option String}
    {r : Goal × Option Finding × Verdict}
    (h : Returns ((comparison_private% evidence) check id a b before after q found) r) :
    Answer (Shown id before a.decl after b.decl) r := by
  rw [(comparison_unfolded% evidence)] at h
  obtain ⟨answer, reason⟩ := found
  dsimp only at h
  split at h
  · cases Returns.of_pure h
    refine ⟨fun f same => ?_, fun low => by cases low⟩
    cases same
    refine .inl ?_
    unfold openGoal clauseFinding functionFinding
    dsimp only
    split <;> rfl
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  split at h
  rotate_left
  · cases Returns.of_pure h
    exact ⟨fun f same => (nomatch same), fun low => by cases low⟩
  rename_i v
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i w _
  have done : ∀ (witness : Witness) (site : Option Token),
      (if id = "BEHAVIOR" then
        ∃ x y, before.run a.decl.name.text witness.args = .ok x ∧
          after.run b.decl.name.text witness.args = .ok y ∧ (x == y) = false ∧
          witness.before = some x ∧ witness.after = some y
      else if id = "COMP-1" ∨ id = "REVERSE-1" then
        Narrows before a.decl after b.decl witness.args
      else Weakens before a.decl after b.decl witness) →
      ∀ (goal : Goal) (baseline : Bool) (location : Option Token) (clauses : List Token),
        Answer (Shown id before a.decl after b.decl) (goal, some {
          issue := {tag := id, owner := some b.decl.name.text, location, clause := site}
          operation := some b.decl.name.text, obligation := some id, witness := some witness
          clauses, baseline }, .refuted) := by
    intro witness site holds goal baseline location clauses
    have shown : Shown id before a.decl after b.decl {
        issue := {tag := id, owner := some b.decl.name.text, location, clause := site}
        operation := some b.decl.name.text, obligation := some id, witness := some witness
        clauses, baseline } := ⟨rfl, rfl, witness, rfl, holds⟩
    exact ⟨fun f same => by cases same; exact .inr shown, fun _ => ⟨_, rfl, shown⟩⟩
  split at h
  · rename_i behavior
    have name : id = "BEHAVIOR" := by simpa using behavior
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i x first
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i y second
    split at h
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i differ
    cases Returns.of_pure h
    refine done _ _ ?_ _ _ _ _
    rw [ite_eq_left name]
    exact ⟨x, y, first, second, by simpa using differ, rfl, rfl⟩
  rename_i notBehavior
  have name : id ≠ "BEHAVIOR" := by simpa using notBehavior
  split at h
  · rename_i domain
    have kind : id = "COMP-1" ∨ id = "REVERSE-1" := by simpa using domain
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i accepted
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i e refused
    split at h
    rotate_left
    · first
      | exact (not_block h).elim
      | obtain ⟨_, bad, _⟩ := Returns.of_bind h
        exact (not_block bad).elim
    rename_i tag
    cases Returns.of_pure h
    refine done _ _ ?_ _ _ _ _
    rw [ite_eq_right name, ite_eq_left kind]
    exact ⟨accepted, e, refused, by simpa using tag⟩
  rename_i notDomain
  have kind : ¬(id = "COMP-1" ∨ id = "REVERSE-1") := by simpa using notDomain
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i y _
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i allowed
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i e refused
  split at h
  rotate_left
  · first
    | exact (not_block h).elim
    | obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  rename_i tag
  cases Returns.of_pure h
  refine done _ _ ?_ _ _ _ _
  rw [ite_eq_right name, ite_eq_right kind]
  exact ⟨y, rfl, allowed, e, refused, by simpa using tag⟩

/-! ### The loop of a function -/

private theorem of_open {α : Type} {refuted : Bool} {unchecked : Failure → α} {check : Control α}
    {value : α} (h : Returns (openAtLimit refuted unchecked check) value) :
    Returns check value ∨ ∃ failure, value = unchecked failure := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind check.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok answer =>
      cases h
      exact .inl ⟨before, _, first⟩
    | error failure =>
      dsimp only at h
      split at h
      · cases h
        exact .inr ⟨failure, rfl⟩
      · cases h
  · cases h

private theorem of_mapped {α : Type} {check : Control α} {value : Except Failure α}
    (h : Returns (Except.ok (ε := Failure) <$> check) value) :
    ∃ answer, value = .ok answer ∧ Returns check answer := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind check.run _ before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok answer =>
      cases h
      exact ⟨answer, rfl, before, _, first⟩
    | error failure => cases h
  · cases h

/-- A property of the state that every turn keeps holds at the end of a loop. -/
private theorem loop_kept {α σ : Type} {body : α → σ → Control (ForInStep σ)} {Kept : σ → Prop}
    (l : List α)
    (turn : ∀ x ∈ l, ∀ s step, Returns (body x s) step → Kept s → ∃ s', step = .yield s' ∧ Kept s')
    (s out : σ) (h : Returns (forIn l s body) out) (start : Kept s) : Kept out := by
  induction l generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    cases Returns.of_pure h
    exact start
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := Returns.of_bind h
    obtain ⟨s', rfl, kept⟩ := turn x (by simp) s step ran start
    exact ih (fun y member => turn y (by simp [member])) s' h kept

/-- What is kept of each finding. -/
private def Backed (old new : UnitK) (a b : Obligation) (f : Finding) : Prop :=
  f.witness = none ∨ f.issue.tag = "OPEN" ∨ Compared old new a.decl b.decl f ∨
    SideCause old new a b f

private theorem combine_refuted {a b : Verdict} (h : a.combine b = .refuted) :
    a = .refuted ∨ b = .refuted := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | cases h

private theorem problems_backed {old new : UnitK} {a b : Obligation} {facts : FunctionReport}
    {reasons : List (String × String)} {baseline : Bool}
    (each : ∀ f ∈ facts.diagnostics, Backed old new a b f) :
    ∀ f ∈ (comparison_private% prerequisiteProblems) facts reasons baseline,
      Backed old new a b f := by
  intro f member
  rw [(comparison_unfolded% prerequisiteProblems)] at member
  obtain ⟨x, kept, rfl⟩ := List.mem_map.mp member
  exact each x (List.mem_filter.mp kept).1

theorem comparedFunctionCauses : ComparedFunctionCauses := by
  intro checkRecord checkEvidence a b old new mutation start facts h
  rw [(comparison_unfolded% compareFunction)] at h
  dsimp only at h
  obtain ⟨oldFacts, oldRan, h⟩ := Returns.of_bind h
  obtain ⟨newFacts, newRan, h⟩ := Returns.of_bind h
  -- What `verify` says of each side.
  have first : ∀ f ∈ oldFacts.diagnostics, Backed old new a b f := fun f member => by
    rcases (functionCauses _ _ _ _ _ oldRan).2.1 f member with opened | cause
    · exact .inr (.inl opened)
    · exact .inr (.inr (.inr (.inl ⟨start, cause⟩)))
  have second : ∀ f ∈ newFacts.diagnostics, Backed old new a b f := fun f member => by
    rcases of_open newRan with ran | ⟨failure, rfl⟩
    · rcases (functionCauses _ _ _ _ _ ran).2.1 f member with opened | cause
      · exact .inr (.inl opened)
      · exact .inr (.inr (.inr (.inr ⟨start, cause⟩)))
    · cases List.mem_singleton.mp member
      exact .inl rfl
  split at h
  · have done : ∀ (report : FunctionReport) (failure : Finding),
        failure.witness = none → failure.issue.tag = "NOT_TOTAL" →
        report.diagnostics = failure ::
          ((comparison_private% prerequisiteProblems) oldFacts
              (Search.recordWithReasons a start).2 true ++
            (comparison_private% prerequisiteProblems) newFacts
              (Search.recordWithReasons b start).2 false) →
        (∀ f ∈ report.diagnostics, Backed old new a b f) ∧
          (report.verdict = .refuted →
            (∃ f ∈ report.diagnostics, Compared old new a.decl b.decl f) ∨
              ∃ f ∈ report.diagnostics, f.issue.tag = "NOT_TOTAL") := by
      intro report failure unseen tag same
      rw [same]
      refine ⟨fun f member => ?_, fun _ => .inr ⟨failure, by simp, tag⟩⟩
      rcases List.mem_cons.mp member with rfl | tail
      · exact .inl unseen
      rcases List.mem_append.mp tail with before | after
      · exact problems_backed first f before
      · exact problems_backed second f after
    repeat' first
      | exact (not_block h).elim
      | (cases Returns.of_pure h; exact done _ _ rfl rfl rfl)
      | (obtain ⟨_, _, h⟩ := Returns.of_bind h)
      | split at h
  split at h
  all_goals
    rename_i mode
    obtain ⟨state, loop, h⟩ := Returns.of_bind h
    have kept := loop_kept (Kept := fun s => (∀ f ∈ s.2.1, Backed old new a b f) ∧
        (s.2.2.1 = .refuted → ∃ f ∈ s.2.1, Compared old new a.decl b.decl f))
      _ (fun x member s step ran holds => by
        have side : (x.1.startsWith "REVERSE" = true ∧ x.1 ∈ ["REVERSE-1", "REVERSE-2"]) ∨
            (x.1.startsWith "REVERSE" = false ∧ x.1 ∈ ["COMP-1", "COMP-2", "BEHAVIOR"]) := by
          have names : x.1 ∈ ["COMP-1", "COMP-2", "REVERSE-1", "REVERSE-2", "BEHAVIOR"] := by
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
          generalize x.1 = id at names ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false] at names
          rcases names with rfl | rfl | rfl | rfl | rfl <;>
            simp [String.startsWith_string_iff, ← Bool.not_eq_true]
        -- Whatever the comparison answered, its finding and its verdict are backed.
        have next : ∀ (r : Goal × Option Finding × Verdict),
            Answer (Compared old new a.decl b.decl) r →
            ∀ s' : Array Goal × Array Finding × Verdict × String × Search.Room × Option Failure,
              s'.2.1 = (match r.2.1 with | some f => s.2.1.push f | none => s.2.1) →
              s'.2.2.1 = s.2.2.1.combine r.2.2 →
              (∀ f ∈ s'.2.1, Backed old new a b f) ∧
                (s'.2.2.1 = .refuted → ∃ f ∈ s'.2.1, Compared old new a.decl b.decl f) := by
          intro r answer s' findings verdict
          obtain ⟨goal, finding, status⟩ := r
          have grows : ∀ f ∈ s.2.1, f ∈ s'.2.1 := fun f old => by
            rw [findings]
            cases finding with
            | none => exact old
            | some _ => exact Array.mem_push_of_mem _ old
          refine ⟨fun f found => ?_, fun low => ?_⟩
          · rw [findings] at found
            cases finding with
            | none => exact holds.1 f found
            | some g =>
              rcases Array.mem_push.mp found with earlier | rfl
              · exact holds.1 f earlier
              rcases answer.1 f rfl with unseen | says
              · exact .inl unseen
              · exact .inr (.inr (.inl says))
          · rw [verdict] at low
            rcases combine_refuted low with before | here
            · obtain ⟨f, found, says⟩ := holds.2 before
              exact ⟨f, grows f found, says⟩
            · obtain ⟨f, same, says⟩ := answer.2 here
              have same : finding = some f := same
              refine ⟨f, ?_, says⟩
              rw [findings, same]
              exact Array.mem_push_self
        have opened : ∀ failure : Failure, Answer (Compared old new a.decl b.decl)
            ((comparison_private% openComparison) b.decl x.1 x.2 failure) := fun failure => by
          rw [(comparison_unfolded% openComparison)]
          refine ⟨fun f same => ?_, fun low => by cases low⟩
          cases same
          exact .inl rfl
        split at ran
        all_goals
          obtain ⟨answered, asked, ran⟩ := Returns.of_bind ran
          have answer : Answer (Compared old new a.decl b.decl)
              (match answered with
                | .ok r => r
                | .error failure =>
                  (comparison_private% openComparison) b.decl x.1 x.2 failure) := by
            first
              | cases Returns.of_pure asked
                exact opened _
              | rcases of_open asked with mapped | ⟨failure, rfl⟩
                rotate_left
                · exact opened _
                obtain ⟨r, rfl, compared⟩ := of_mapped mapped
                dsimp only
                rcases side with ⟨reverse, known⟩ | ⟨forward, known⟩
                · rw [ite_eq_left reverse] at compared
                  have says := evidence_answer compared
                  exact ⟨fun f same => (says.1 f same).imp id (fun s => .inr ⟨_, known, s⟩),
                    fun low => (says.2 low).imp fun f s => ⟨s.1, .inr ⟨_, known, s.2⟩⟩⟩
                · rw [ite_eq_right (by simp [forward])] at compared
                  have says := evidence_answer compared
                  exact ⟨fun f same => (says.1 f same).imp id (fun s => .inl ⟨_, known, s⟩),
                    fun low => (says.2 low).imp fun f s => ⟨s.1, .inl ⟨_, known, s.2⟩⟩⟩
          cases answered with
          | ok r =>
            dsimp only at ran answer
            obtain ⟨goal, finding, status⟩ := r
            cases finding
            all_goals
              dsimp only at ran
              repeat' split at ran
              all_goals
                cases Returns.of_pure ran
                exact ⟨_, rfl, next _ answer _ rfl rfl⟩
          | error failure =>
            simp only [(comparison_unfolded% openComparison)] at ran answer
            repeat' split at ran
            all_goals
              cases Returns.of_pure ran
              exact ⟨_, rfl, next _ answer _ rfl rfl⟩)
      _ _ loop ⟨fun f found => by simp at found, fun low => by cases low⟩
    have done : facts.diagnostics = state.2.1.toList ∧ facts.verdict = state.2.2.1 := by
      split at h
      all_goals
        cases Returns.of_pure h
        exact ⟨rfl, rfl⟩
    rw [done.1, done.2]
    refine ⟨fun f found => kept.1 f (Array.mem_toList_iff.mp found), fun low => .inl ?_⟩
    obtain ⟨f, found, says⟩ := kept.2 low
    exact ⟨f, Array.mem_toList_iff.mpr found, says⟩

end Pendula.Proof.Comparison
