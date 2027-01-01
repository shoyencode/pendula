import Pendula.Proof.Pilot
import Pendula.Proof.ReplayCore

/-!
The soundness theorem of K/2, stated, and reduced to three links about the code of
the pilot. The links are proven in `PilotDecision.lean`, `PilotWitness.lean` and
`PilotClosure.lean`, and `PilotTheorems.lean` proves `PilotSound`, `PilotFacts`
and `PilotVerdict` from them. Independent reviews are on issues #38 and #53;
`docs/K2.md` says which checker is official and what each one asks to trust.

`PilotSound` is the goal. `pilotSound_of_links` proves that the three links are
enough to obtain it. The same links give `PilotFacts`,
about every fact that K/2 reports, strict or not.

## What the theorem does not cover

All of this stays trusted:

* the parser, the reader and the compiler, which turn the user's source into the
  `Model` of each obligation (the official checker trusts them too);
* reading the certificate, and reading arguments written as text (`UnitK.run`,
  used by `pendula run` and to replay the witnesses of a report);
* the facts that a report derives without the pilot, and how the report is printed
  and turned into an exit code (`PilotVerdict` only says what a `proved` report
  of `replayWith` means);
* Lean's compiler and runtime, which run the pilot: the kernel checks the general
  theorem once, not each run;
* the elaborator that writes `pilotUnit` from the nine modules. The theorem is
  about `pilotUnit` as it is, whatever the files say.

K/2 may refuse a certificate that the official checker accepts, because of its
limits; these theorems say nothing about refusals.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- Some execution of `action` ends normally with `value`. -/
def Returns {α : Type} (action : Control α) (value : α) : Prop :=
  ∃ before after, action.run before = .ok (.ok value) after

/-- The pilot accepts the certificate record `r` for the obligation `o` as strict. -/
def Accepts (o : Obligation) (r : Record) : Prop :=
  ∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) true

/-- The soundness theorem of K/2. -/
def PilotSound : Prop :=
  ∀ (o : Obligation) (r : Record), Accepts o r → o.model.Strict

/-- What a successful `pilotEvidence` establishes about its formula. -/
def Established (q : Formula) : Evidence → Prop
  | .witness values => q.eval values = true
  | .closed _ => q.Empty
  | .unknown => True
  | .split _ _ => q.Empty

/-- What a normal return of `pilotCheck` establishes, whatever the Boolean. -/
def PilotFacts : Prop :=
  ∀ (o : Obligation) (r : Record) (strict : Bool),
    (∃ remaining : IO.Ref Budget, Returns (pilotCheck pilotUnit remaining o r) strict) →
    (∀ v, r.domain = .witness v → o.model.InhabitedDomain) ∧
    (r.domain.isClosed = true → o.model.domain.Empty) ∧
    (r.violation.isClosed = true → o.model.Correct) ∧
    (∀ v, r.violation = .witness v → o.model.violation.eval v = true) ∧
    (r.undefinedPost.isClosed = true → o.model.Defined) ∧
    (∀ v, r.undefinedPost = .witness v → o.model.undefinedPost.eval v = true) ∧
    (r.ambiguous.isClosed = true → o.model.Unique) ∧
    (∀ v, r.ambiguous = .witness v → o.model.ambiguous.eval v = true) ∧
    (∀ q e, o.alternative r.violation = some q → r.alternative = some e → Established q e)

/--
The promise made to the user, about a whole certificate: a `proved` report means
that every obligation is strict. It goes through `replayWith`, which both checkers
share; `PilotTheorems.lean` proves it.
-/
def PilotVerdict : Prop :=
  ∀ (f : Snapshot.Frozen) (cert : Certificate) (report : Report) (before after),
    (replayWith (preparePilot pilotUnit) f cert).run before = .ok (.ok report) after →
    report.verdict = .proved →
    ∃ tasks, obligations f = .ok tasks ∧ ∀ o ∈ tasks, o.model.Strict

/-! ### The three links -/

/-- `Decision.pdl`: "strict" is answered only if all four facts hold. -/
def DecisionLink (unit : UnitK) : Prop :=
  ∀ (a b c d : Bool) (budget left : Budget),
    (decision unit "strict" [a, b, c, d]).run budget = .ok (true, left) →
      a = true ∧ b = true ∧ c = true ∧ d = true

/-- Circuit, linear evaluation and comparison: an accepted witness satisfies the formula. -/
def WitnessLink (unit : UnitK) : Prop :=
  ∀ (f : Formula) (width : Nat) (values : Assignment) (budget left : Budget),
    (checkWitness unit f width values).run budget = .ok (true, left) → f.eval values = true

/-- Column sums: a branch the pilot closes is closed by the Lean checker too. -/
def ClosureLink (unit : UnitK) : Prop :=
  ∀ (rows : Formula.Branch) (weights : List Nat) (budget left : Budget),
    (closeBranch unit rows weights).run budget = .ok (true, left) →
      Formula.check [rows] [weights] = true

/-! ### The links are enough -/

namespace Returns

variable {α β : Type}

theorem of_bind {a : Control α} {f : α → Control β} {v : β} (h : Returns (a >>= f) v) :
    ∃ x, Returns a x ∧ Returns (f x) v := by
  obtain ⟨before, after, h⟩ := h
  change EST.bind (a.run) (ExceptT.bindCont f) before = _ at h
  unfold EST.bind at h
  split at h
  · rename_i result middle first
    cases result with
    | ok x => exact ⟨x, ⟨before, middle, first⟩, ⟨middle, after, h⟩⟩
    | error e => cases h
  · cases h

theorem of_pure {v w : α} (h : Returns (Pure.pure v) w) : v = w := by
  obtain ⟨before, after, h⟩ := h
  cases h
  rfl

theorem of_throw {e : Failure} {v : α} (h : Returns (MonadExceptOf.throw e : Control α) v) :
    False := by
  obtain ⟨before, after, h⟩ := h
  cases h

end Returns

private theorem not_block {α : Type} {tag detail : String} {v : α}
    (h : Returns (block (α := α) tag detail) v) : False :=
  Returns.of_throw h

private theorem not_reject {α : Type} {reason : String} {v : α}
    (h : Returns (rejectCertificate (α := α) reason) v) : False :=
  Returns.of_throw h

private theorem of_fromCheck {α : Type} {result : Except String α} {v : α}
    (h : Returns (fromCheck result) v) : result = .ok v := by
  unfold fromCheck at h
  split at h
  · rw [Returns.of_pure h]
  all_goals first
    | exact (not_block h).elim
    | exact (not_reject h).elim

private theorem of_consume {α : Type} {remaining : IO.Ref Budget} {work : Work α} {v : α}
    (h : Returns (consume remaining work) v) :
    ∃ budget left, work.run budget = .ok (v, left) := by
  unfold consume at h
  obtain ⟨budget, _, h⟩ := Returns.of_bind h
  obtain ⟨pair, ran, h⟩ := Returns.of_bind h
  obtain ⟨value, left⟩ := pair
  obtain ⟨_, _, h⟩ := Returns.of_bind h
  have eq := Returns.of_pure h
  subst eq
  exact ⟨budget, left, of_fromCheck ran⟩

private theorem closed_rows {unit : UnitK} (link : ClosureLink unit)
    {remaining : IO.Ref Budget} {label : String}
    (xs : List (Formula.Branch × List Nat)) {out : PUnit}
    (h : Returns (ForIn.forIn xs PUnit.unit fun x _ => do
      let ok ← consume remaining (closeBranch unit x.1 x.2)
      if ok = true then pure (ForInStep.yield PUnit.unit)
      else do
        rejectCertificate (α := PUnit) s!"K2_PILOT_CLOSURE {label}"
        pure (ForInStep.yield PUnit.unit)) out) :
    ∀ x ∈ xs, Formula.check [x.1] [x.2] = true := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, first, h⟩ := Returns.of_bind h
    obtain ⟨ok, ran, first⟩ := Returns.of_bind first
    cases ok with
    | false =>
      obtain ⟨_, bad, _⟩ := Returns.of_bind first
      exact (not_reject bad).elim
    | true =>
      have eq := Returns.of_pure first
      subst eq
      obtain ⟨budget, left, ran⟩ := of_consume ran
      intro y member
      rcases List.mem_cons.mp member with rfl | tail
      · exact link _ _ _ _ ran
      · exact ih h y tail

private theorem check_of_rows (rows : Formula.Branches) (ws : Formula.Weights)
    (length : rows.length = ws.length)
    (each : ∀ x ∈ rows.zip ws, Formula.check [x.1] [x.2] = true) :
    Formula.check rows ws = true := by
  rw [Formula.checkColumns]
  refine ⟨length, fun p member => ?_⟩
  have single := (Formula.checkColumns [p.1] [p.2]).mp (each p member)
  exact single.2 (p.1, p.2) (by simp)

private theorem closed_paths {unit : UnitK} (link : ClosureLink unit)
    {remaining : IO.Ref Budget} {label : String} {rows : Formula.Branches}
    {weights : Formula.Weights} {out : Unit}
    (h : Returns (closePaths unit remaining label rows weights) out) :
    Formula.check rows weights = true := by
  unfold closePaths at h
  split at h
  · rename_i admissible
    have length : rows.length = weights.length := by
      unfold admissibleWeights at admissible
      simp at admissible
      exact admissible.1
    first
      | exact check_of_rows _ _ length (closed_rows link _ h)
      | (obtain ⟨_, loop, _⟩ := Returns.of_bind h
         exact check_of_rows _ _ length (closed_rows link _ loop))
  · obtain ⟨_, bad, _⟩ := Returns.of_bind h
    exact (not_reject bad).elim

theorem evidence_sound {unit : UnitK} (witness : WitnessLink unit)
    (closure : ClosureLink unit) {remaining : IO.Ref Budget} {label : String} {q : Formula}
    {width : Nat} {e : Evidence} {out : Unit}
    (h : Returns (pilotEvidence unit remaining label q width e) out) : Established q e := by
  cases e with
  | unknown => trivial
  | witness values =>
    unfold pilotEvidence at h
    obtain ⟨ok, ran, h⟩ := Returns.of_bind h
    cases ok with
    | false =>
      exact (not_reject h).elim
    | true =>
      obtain ⟨budget, left, ran⟩ := of_consume ran
      exact witness q width values budget left ran
  | closed weights =>
    unfold pilotEvidence at h
    dsimp only at h
    split at h
    · exact Formula.closed q weights (closed_paths closure h)
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
  | split tree weights =>
    unfold pilotEvidence at h
    dsimp only at h
    split at h
    · split at h
      · rename_i rows listed
        exact Split.closed q tree rows weights listed (closed_paths closure h)
      · exact (not_reject h).elim
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim

/-- A claim that a formula is empty, whatever its form, is established as one. -/
theorem Established.empty {q : Formula} {e : Evidence} (established : Established q e)
    (claimed : e.isClosed = true) : q.Empty := by
  cases e with
  | closed _ => exact established
  | split _ _ => exact established
  | witness _ => cases claimed
  | unknown => cases claimed

private theorem loop_evidence {unit : UnitK} (witness : WitnessLink unit)
    (closure : ClosureLink unit) {remaining : IO.Ref Budget} {name : String} {width : Nat}
    (xs : List (String × Formula × Evidence)) {out : PUnit}
    (h : Returns (ForIn.forIn xs PUnit.unit fun x _ => do
      pilotEvidence unit remaining (toString name ++ toString "/" ++ toString x.1) x.2.1 width x.2.2
      pure (ForInStep.yield PUnit.unit)) out) :
    ∀ x ∈ xs, Established x.2.1 x.2.2 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, first, h⟩ := Returns.of_bind h
    obtain ⟨_, ran, first⟩ := Returns.of_bind first
    have eq := Returns.of_pure first
    subst eq
    intro y member
    rcases List.mem_cons.mp member with rfl | tail
    · exact evidence_sound witness closure ran
    · exact ih h y tail

/-- The part of `pilotCheck` after the size limit: acceptance gives the four facts. -/
private theorem pilotSound_body {unit : UnitK} (decide : DecisionLink unit) {remaining : IO.Ref Budget}
    {o : Obligation} {r : Record} {rest : Control Bool}
    (rest_eq : rest = consume remaining (decision unit "strict"
      [match r.domain with | .witness _ => true | _ => false,
       r.violation.isClosed, r.undefinedPost.isClosed, r.ambiguous.isClosed]))
    (accepted : Returns rest true)
    (domain : Established o.model.domain r.domain)
    (violation : Established o.model.violation r.violation)
    (undefinedPost : Established o.model.undefinedPost r.undefinedPost)
    (ambiguous : Established o.model.ambiguous r.ambiguous) : o.model.Strict := by
  subst rest_eq
  obtain ⟨budget, left, ran⟩ := of_consume accepted
  obtain ⟨d, v, u, a⟩ := decide _ _ _ _ _ _ ran
  cases hd : r.domain <;> rw [hd] at d domain <;> simp at d
  exact o.model.strict (o.model.inhabited _ domain) (o.model.correct (violation.empty v))
    (o.model.defined (undefinedPost.empty u)) (o.model.unique (ambiguous.empty a))

theorem pilotSound_of_links
    (decide : DecisionLink pilotUnit) (witness : WitnessLink pilotUnit)
    (closure : ClosureLink pilotUnit) : PilotSound := by
  intro o r ⟨remaining, h⟩
  unfold pilotCheck at h
  dsimp only at h
  split at h
  · -- Over the size limit, the pilot only refuses.
    exfalso
    repeat' first
      | exact Bool.false_ne_true (Returns.of_pure h)
      | exact not_block (Returns.of_bind h).choose_spec.1
      | exact not_reject (Returns.of_bind h).choose_spec.1
      | split at h
  · -- Splits over the budget of the function only end in a refusal.
    split at h
    rotate_left
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
    -- The loop over the four evidences, one turn at a time.
    obtain ⟨_, loop, h⟩ := Returns.of_bind h
    have each := loop_evidence witness closure _ loop
    have domain := each ("domain_inhabited", o.model.domain, r.domain) (by simp)
    have violation := each ("total_correctness", o.model.violation, r.violation) (by simp)
    have undefinedPost := each ("postconditions_defined", o.model.undefinedPost, r.undefinedPost)
      (by simp)
    have ambiguous := each ("result_uniqueness", o.model.ambiguous, r.ambiguous) (by simp)
    dsimp only at domain violation undefinedPost ambiguous
    cases shape : o.alternative r.violation <;> cases given : r.alternative <;>
      rw [shape, given] at h <;> dsimp only at h
    · exact pilotSound_body decide rfl h domain violation undefinedPost ambiguous
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_reject bad).elim
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_reject bad).elim
    · obtain ⟨_, _, h⟩ := Returns.of_bind h
      exact pilotSound_body decide rfl h domain violation undefinedPost ambiguous

private theorem facts_of {o : Obligation} {r : Record}
    (d : Established o.model.domain r.domain) (v : Established o.model.violation r.violation)
    (u : Established o.model.undefinedPost r.undefinedPost)
    (a : Established o.model.ambiguous r.ambiguous)
    (alt : ∀ q e, o.alternative r.violation = some q → r.alternative = some e → Established q e) :
    (∀ v, r.domain = .witness v → o.model.InhabitedDomain) ∧
    (r.domain.isClosed = true → o.model.domain.Empty) ∧
    (r.violation.isClosed = true → o.model.Correct) ∧
    (∀ v, r.violation = .witness v → o.model.violation.eval v = true) ∧
    (r.undefinedPost.isClosed = true → o.model.Defined) ∧
    (∀ v, r.undefinedPost = .witness v → o.model.undefinedPost.eval v = true) ∧
    (r.ambiguous.isClosed = true → o.model.Unique) ∧
    (∀ v, r.ambiguous = .witness v → o.model.ambiguous.eval v = true) ∧
    (∀ q e, o.alternative r.violation = some q → r.alternative = some e → Established q e) := by
  refine ⟨fun x h => ?_, d.empty, fun h => o.model.correct (v.empty h), fun x h => ?_,
    fun h => o.model.defined (u.empty h), fun x h => ?_, fun h => o.model.unique (a.empty h),
    fun x h => ?_, alt⟩
  · rw [h] at d; exact o.model.inhabited x d
  · rw [h] at v; exact v
  · rw [h] at u; exact u
  · rw [h] at a; exact a

theorem pilotFacts_of_links (witness : WitnessLink pilotUnit) (closure : ClosureLink pilotUnit) :
    PilotFacts := by
  intro o r b ⟨remaining, h⟩
  unfold pilotCheck at h
  dsimp only at h
  split at h
  · -- over the size limit: every evidence is unknown
    cases hd : r.domain <;> rw [hd] at h <;> dsimp only at h <;>
      first | exact (not_block (Returns.of_bind h).choose_spec.1).elim | skip
    cases hv : r.violation <;> rw [hv] at h <;> dsimp only at h <;>
      first | exact (not_block (Returns.of_bind h).choose_spec.1).elim | skip
    cases hu : r.undefinedPost <;> rw [hu] at h <;> dsimp only at h <;>
      first | exact (not_block (Returns.of_bind h).choose_spec.1).elim | skip
    cases ha : r.ambiguous <;> rw [ha] at h <;> dsimp only at h <;>
      first | exact (not_block (Returns.of_bind h).choose_spec.1).elim | skip
    refine ⟨by simp, by simp [Evidence.isClosed], by simp [Evidence.isClosed], by simp,
      by simp [Evidence.isClosed], by simp, by simp [Evidence.isClosed], by simp,
      fun q e hq _ => ?_⟩
    simp [Obligation.alternative] at hq
  · split at h
    rotate_left
    · obtain ⟨_, bad, _⟩ := Returns.of_bind h
      exact (not_block bad).elim
    obtain ⟨_, loop, h⟩ := Returns.of_bind h
    have each := loop_evidence witness closure _ loop
    have d := each ("domain_inhabited", o.model.domain, r.domain) (by simp)
    have v := each ("total_correctness", o.model.violation, r.violation) (by simp)
    have u := each ("postconditions_defined", o.model.undefinedPost, r.undefinedPost) (by simp)
    have a := each ("result_uniqueness", o.model.ambiguous, r.ambiguous) (by simp)
    dsimp only at d v u a
    refine facts_of d v u a fun q e hq he => ?_
    rw [hq, he] at h
    dsimp only at h
    obtain ⟨_, ran, _⟩ := Returns.of_bind h
    exact evidence_sound witness closure ran

/-- Comparison queries (`diff`, `mutations`) call `pilotEvidence` directly. -/
theorem comparison_of_links (witness : WitnessLink pilotUnit) (closure : ClosureLink pilotUnit)
    {remaining : IO.Ref Budget} {label : String} {q : Formula} {width : Nat} {e : Evidence}
    {out : Unit}
    (h : Returns (pilotEvidence pilotUnit remaining label q width e) out) : Established q e :=
  evidence_sound witness closure h

end Pendula.Proof.Pilot
