import Pendula.Render
import Pendula.Proof.Search
import Pendula.Proof.Replay
import Pendula.Proof.Comparison
import Pendula.Proof.Split

-- Issue #64: a function whose formulas are over the budget is refused before they are built,
-- and case splits have a budget of nodes. The counts are compared with the formulas built
-- for real.
open System Lean Elab Term Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Comparison

local elab "comparison_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.ComparisonCore (`Pendula.Proof.Comparison ++ n.getId))

local elab "semantics_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

/-! ### Every obligation that the reader hands out is within the budget -/

private theorem bindOk {α β : Type} {a : Except String α} {f : α → Except String β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem forInKeeps {α σ : Type} {body : α → σ → Except String (ForInStep σ)}
    (P : σ → Prop) {l : List α} {s out : σ} (h : forIn l s body = .ok out) (start : P s)
    (turn : ∀ x s step, body x s = .ok step → P s → ∃ s', step = .yield s' ∧ P s') : P out := by
  induction l generalizing s with
  | nil => cases h; exact start
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, ran, h⟩ := bindOk h
    obtain ⟨s', rfl, kept⟩ := turn _ _ _ ran start
    exact ih h kept

private theorem budgetedFits (m : Model) : m.budgeted.fits = true := by
  unfold Model.budgeted
  split
  · assumption
  · rfl

private theorem mapped {ε α : Type} {g : ε → ε} {x : Except ε α} {v : α}
    (h : x.mapError g = .ok v) : x = .ok v := by
  cases x with
  | error e => cases h
  | ok y => exact h

-- The model that an obligation was made from, before the budget, carries the mark of the
-- obligation when it is over it.
theorem marked (f : Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, ∃ ctx m work state, ((semantics_private% describe) ctx).run state = .ok (m, work) ∧
      (semantics_private% Context.decl) ctx = o.decl ∧ o.model = m.budgeted ∧ (m.fits = false → o.notBuilt = true) := by
  unfold obligations at h
  obtain ⟨_, _, h⟩ := bindOk h
  dsimp only at h
  obtain ⟨last, loop, h⟩ := bindOk h
  have all : ∀ o ∈ last.2.toList,
      ∃ ctx m work state, ((semantics_private% describe) ctx).run state = .ok (m, work) ∧
        (semantics_private% Context.decl) ctx = o.decl ∧ o.model = m.budgeted ∧ (m.fits = false → o.notBuilt = true) := by
    refine forInKeeps (fun s : List (String × Sym) × Array Obligation =>
      ∀ o ∈ s.2.toList,
        ∃ ctx m work state, ((semantics_private% describe) ctx).run state = .ok (m, work) ∧
          (semantics_private% Context.decl) ctx = o.decl ∧ o.model = m.budgeted ∧ (m.fits = false → o.notBuilt = true))
      loop (by simp) ?_
    intro d s step ran known
    split at ran
    · obtain ⟨⟨trace, work⟩, _, ran⟩ := bindOk ran
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := bindOk ran
      split at ran
      rotate_left
      · obtain ⟨_, bad, _⟩ := bindOk ran
        cases bad
      split at ran
      all_goals
        obtain ⟨v, _, ran⟩ := bindOk ran
        split at ran
        · cases ran
          exact ⟨_, rfl, known⟩
        · obtain ⟨_, bad, _⟩ := bindOk ran
          cases bad
    · obtain ⟨⟨model, work⟩, described, ran⟩ := bindOk ran
      cases ran
      refine ⟨_, rfl, fun o member => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
      rcases member with old | new
      · exact known o old
      · subst new
        refine ⟨_, model, work, _, mapped described, rfl, rfl, fun over => ?_⟩
        simp [Obligation.notBuilt, over]
  split at h
  · obtain ⟨_, bad, _⟩ := bindOk h
    cases bad
  cases h
  exact all

theorem budgeted (f : Frozen) (tasks : List Obligation) (h : obligations f = .ok tasks) :
    ∀ o ∈ tasks, o.model.fits = true := by
  intro o member
  obtain ⟨_, m, _, _, _, _, model, _⟩ := marked f tasks h o member
  rw [model]
  exact budgetedFits m

/-! ### The stand-in for a function over the budget -/

-- It is never correct, so never strict, and each of its formulas holds for some input.
theorem refusedNotCorrect : ¬ Model.refused.Correct := by
  intro correct
  obtain ⟨_, ran⟩ := (correct []).2 rfl
  cases ran

example : Model.refused.domain.eval [] = true := rfl
example : Model.refused.violation.eval [] = true := rfl
example : Model.refused.undefinedPost.eval [0] = true := rfl
example : Model.refused.ambiguous.eval [1] = true := rfl

/-! ### The counts -/

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw <| IO.userError what

private def formulas (m : Model) : List Formula := [m.domain, m.violation, m.undefinedPost, m.ambiguous]

private def largest (m : Model) : Nat := (formulas m).foldl (fun n f => max n (formulaSize f)) 0

-- `2^depth` paths, each returning a number.
private def paths (depth : Nat) (guard : Formula) : Flow :=
  match depth with
  | 0 => .stop (.returned (.num (.const 0)))
  | n+1 => .branch guard (paths n guard) (paths n guard)

private def model (depth : Nat) : Model :=
  let entry := Flow.branch (.lit true) (.stop (.returned (.flag (.lit true)))) (.stop .outside)
  let flow := paths depth (.test ⟨.var 0, .const 0⟩)
  ⟨entry, flow, flow, flow⟩

private def testCounts : IO Unit := do
  let small := model 4
  let size := largest small
  check (small.fits size && !small.fits (size - 1)) "count of a model differs from its formulas"
  -- About 10 * 4^depth nodes for "unique": 2.6 million at depth 9, 10 million at depth 10.
  check (model 9).fits "a model under the budget is refused"
  check (!(model 10).fits) "a model over 5,000,000 nodes is accepted"
  -- Far over: the count stops at the budget instead of walking 4^24 pairs.
  check (!(model 24).fits) "a model far over the budget is accepted"
  -- The comparison of two bodies pairs their paths when the guards differ.
  let other := fun (depth : Nat) =>
    let flow := paths depth (.test ⟨.var 1, .const 0⟩)
    ({model depth with checkedBody := flow} : Model)
  let size := formulaSize ((comparison_private% differentBody) (model 4) (other 4))
  check (bodiesFit (model 4) (other 4) size && !bodiesFit (model 4) (other 4) (size - 1))
    "count of the compared bodies differs from their formula"
  check (!bodiesFit (model 12) (other 12)) "compared bodies over the budget are accepted"
  -- What `mutations` compares: the real formula under the budget, `overBudget` above it.
  let compared := fun (d : Nat) =>
    formulaSize ((comparison_private% comparedBody) (model d) (other d))
  check (compared 4 == size) "a small comparison of bodies is refused"
  check (compared 12 == formulaSize overBudget) "`mutations` builds a formula over the budget"

private def testTreeBudget : IO Unit := do
  let rec full : Nat → Split
    | 0 => .leaf
    | n+1 => .node (full n) (full n)
  -- 8,191 nodes, leaves included, then the same again for the function's next goal.
  check ((full 12).charge maxTreeNodes == some 1) "count of a split"
  check (((full 12).charge maxTreeNodes).bind (full 12).charge == none) "budget of two goals"
  check ((full 13).charge maxTreeNodes == none) "split over the budget"
  let useless := (List.range 5000).foldl (fun s _ => Split.node s .leaf) .leaf
  check (useless.charge maxTreeNodes == none) "useless splits within the budget"

/-! ### The hostile programs of the review of issue 59, as far as today's reading goes -/

private def frozen (tmp : FilePath) (name source : String) : IO Frozen := do
  let root := tmp / name
  IO.FS.createDir root
  IO.FS.writeFile (root / "M.pdl") source
  IO.FS.createDirAll (tmp / "pds")
  let .ok (_, f) ← captureFrozen root.toString (tmp / "pds").toString
    | throw <| IO.userError s!"{name}: capture"
  return f

private def testHostile (tmp : FilePath) : IO Unit := do
  -- A long `if` chain with a record result: "unique" is the contract times itself.
  let chain := " ".intercalate ((List.range 49).map fun i => s!"if x <= {i} then true else")
  let wide ← frozen tmp "wide" s!"module M; record Wide \{ a:I32, b:I32, c:I32, d:I32 }
    fn wide(x:I32) -> Wide ensures all: ({chain} true); \{ Wide \{ a:x, b:x, c:x, d:x } }"
  -- Twice `x` is one of the first 70 odd numbers: parity, which splits cannot refute cheaply.
  let odd := " or ".intercalate ((List.range 70).map fun i => s!"as_int(x)+as_int(x)=as_int({2*i+1})")
  let parity ← frozen tmp "parity" s!"module M; fn f(x:I32) -> I32 requires odd: {odd};
    ensures same: result=x; \{x}"
  -- Splitting refutes the first one: its result is free, and the search (issue 67) now finds
  -- two results. The second stays refused.
  for (f, goal, refused) in [(wide, "unique", false), (parity, "domain", true)] do
    let [o] ← IO.ofExcept (obligations f) | throw <| IO.userError "one function expected"
    let (record, reasons) := Search.recordWithReasons o
    if refused then check (reasons.contains (goal, "BRANCH_LIMIT")) s!"{goal}: BRANCH_LIMIT"
    else check (record.ambiguous matches .witness _) s!"{goal}: no counterexample"
    let size := largest o.model
    check (o.model.fits size && !o.model.fits (size - 1)) s!"{goal}: count {size}"

/-! ### A function over the budget leaves only its own goals open -/

-- No program within 4,096 reading steps passes 5,000,000 nodes, so the budget is lowered
-- here: the obligations, the search, the kernel check and the report are the real ones.
private def testOversized (tmp : FilePath) : IO Unit := do
  let chain := " ".intercalate ((List.range 39).map fun i => s!"if x <= {i} then true else")
  let two ← frozen tmp "two" s!"module M;
    fn big(x:I32) -> I32 ensures all: ({chain} true) and result=x; \{x}
    fn bad(x:I32) -> I32 ensures same: result=x; \{99}"
  let [big, bad] ← IO.ofExcept (obligations two) | throw <| IO.userError "two functions expected"
  let cap := 1000
  check (!big.model.fits cap && bad.model.fits cap) "the cap must split the two functions"
  let env ← Kernel.environment
  let confirmed := fun (o : Obligation) => do
    let sites := if o.model.fits cap then o.sites else #[Obligation.overBudgetSite]
    let small := {o with model := o.model.budgeted cap, sites}
    match ← (confirm env two.unit small (Search.record small)).run with
    | .ok facts => pure facts
    | .error failure => throw <| IO.userError s!"refused the run: {failure.issue.tag}"
  let first ← confirmed big
  let second ← confirmed bad
  check (first.verdict == .indeterminate && first.diagnostics.length == 4 &&
    first.diagnostics.all (fun f => f.reason == some "BRANCH_LIMIT" &&
      f.issue.owner == some "M::big" && f.issue.location.isSome))
    "the large function does not leave its goals open with BRANCH_LIMIT"
  check (second.verdict == .refuted && second.diagnostics.any (·.issue.tag == "POSTCONDITION"))
    "the other function's failure is hidden"
  let report : Report := {current := two, subject := "", functions := [first, second]}
  check (report.verdict == .refuted) "the run passes"
  -- The mark alone stops the search, whatever the model says.
  let (_, reasons) := Search.recordWithReasons {bad with sites := #[Obligation.overBudgetSite]}
  check (reasons == ["domain", "execution", "defined", "unique"].map (·, "BRANCH_LIMIT"))
    "a marked function is searched"
  -- `mutations` does not search a comparison of two bodies that is over the budget, even
  -- when a search would close its formula.
  let huge := fun (v : Nat) =>
    let flow := paths 12 (.test ⟨.var v, .const 0⟩)
    {bad with model := {model 12 with checkedBody := flow}}
  let never := fun (_ : Nat) (_ : Formula) (_ : Evidence) =>
    (block "SEARCHED" : Control Unit)
  let compared := (comparison_private% evidence) never "BEHAVIOR" (huge 0) (huge 1)
    two.unit two.unit (.lit false)
  match ← compared.run with
  | .ok (_, some finding, .indeterminate) =>
    check (finding.reason == some "BRANCH_LIMIT") "reason of a comparison over the budget"
  | _ => throw <| IO.userError "a comparison over the budget is searched"
  -- The real reader marks nothing here: the report shows every formula.
  check (!(Pendula.Diagnostics.reportText {verbose := true} report).contains "not built")
    "a formula that was built is shown as not built"

/-! ### What was refused as false stays refused -/

private def testForged (tmp : FilePath) : IO Unit := do
  let source := fun (body : String) =>
    s!"module M; fn f(x:I32) -> I32 ensures same: result=x; \{{body}}"
  let good ← frozen tmp "good" (source "x")
  let bad ← frozen tmp "bad" (source "99")
  let honest ← Search.generate good
  let own ← Search.generate bad
  let [proof] := honest.records | throw <| IO.userError "one record expected"
  let [record] := own.records | throw <| IO.userError "one record expected"
  let .closed rows := proof.violation | throw <| IO.userError "no proof to forge from"
  let .witness _ := record.violation | throw <| IO.userError "no counterexample"
  let refused := fun (f : Frozen) (r : Record) => do
    let c : Certificate := {own with snapshot := f.id, subject := ← sha256 f.unit.render, records := [r]}
    match ← (replay f c).run with
    | .error _ => pure ()
    | .ok report => check (report.verdict != .proved) "a false certificate is accepted"
  -- The proof of the true program, then weights of zero, then a false counterexample.
  refused bad {record with violation := proof.violation}
  refused bad {record with violation := .closed (rows.map (·.map fun _ => 0))}
  refused good {proof with violation := .witness [0]}

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testCounts
  testTreeBudget
  testHostile tmp
  testOversized tmp
  testForged tmp
  IO.println "size budgets: OK"
