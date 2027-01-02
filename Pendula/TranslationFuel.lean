import Pendula.EvalLemmas
import Pendula.TranslationStatement

/-!
Once some fuel is enough for a reading, more of it changes nothing but the fuel that is
left. This is the first of the lemmas that `Faithful` needs to give `Translation`
(issue #170): it holds of the evaluator alone.
-/

set_option autoImplicit false

namespace Pendula.Front

/-- The run did not stop for lack of fuel. -/
def Ended {α : Type} (r : Except Issue α) : Prop := ∀ e, r = .error e → e.tag ≠ "EVAL_LIMIT"

/-- The same run, with `k` more fuel left. -/
def more {α : Type} (k : Nat) (r : Except Issue (α × Nat)) : Except Issue (α × Nat) :=
  r.map fun p => (p.1, p.2 + k)

/-- A run of `a` that ends does the same with more fuel. -/
def Grows {α : Type} (a : EvalM α) : Prop := ∀ s k, Ended (a.run s) → a.run (s + k) = more k (a.run s)

namespace Grows

variable {α β : Type}

theorem pure (v : α) : Grows (Pure.pure v : EvalM α) := fun _ _ _ => rfl

theorem throw (e : Issue) : Grows (MonadExceptOf.throw e : EvalM α) := fun _ _ _ => rfl

theorem bind {a : EvalM α} {f : α → EvalM β} (h : Grows a) (next : ∀ v, Grows (f v)) :
    Grows (a >>= f) := by
  intro s k ended
  simp only [StateT.run_bind] at ended ⊢
  cases first : a.run s with
  | error e =>
    rw [first] at ended
    have same := h s k (by rw [first]; intro e' same; cases same; exact ended e rfl)
    rw [same, first]
    rfl
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [first] at ended
    have same := h s k (by rw [first]; intro e' same; cases same)
    rw [same, first]
    exact next v mid k ended

/-- A handler that only says more about the error: the tag stays. -/
theorem tryCatch {a : EvalM α} {f : Issue → EvalM α} (h : Grows a)
    (rethrows : ∀ e, ∃ e' : Issue, f e = MonadExceptOf.throw e' ∧ e'.tag = e.tag) :
    Grows (MonadExceptOf.tryCatch a f) := by
  have unfoldCatch : ∀ s, (MonadExceptOf.tryCatch a f : EvalM α).run s =
      match a.run s with
      | .ok r => .ok r
      | .error e => (f e).run s := by
    intro s
    show Except.tryCatch (a s) (fun e => f e s) = _
    cases h : a s <;> simp [Except.tryCatch, StateT.run, h]
  intro s k ended
  rw [unfoldCatch] at ended
  rw [unfoldCatch, unfoldCatch]
  cases first : a.run s with
  | ok r =>
    have same := h s k (by rw [first]; intro e' same; cases same)
    rw [same, first]
    rfl
  | error e =>
    rw [first] at ended
    obtain ⟨e', is, tag⟩ := rethrows e
    dsimp only at ended
    rw [is] at ended
    have other : e.tag ≠ "EVAL_LIMIT" := tag ▸ ended e' rfl
    have same := h s k (by rw [first]; intro x same; cases same; exact other)
    rw [same, first]
    show (f e).run (s + k) = more k ((f e).run s)
    rw [is]
    rfl

/-- The same, in the form in which the evaluator writes it. -/
theorem caught {a : EvalM α} {f : Issue → EvalM α} (h : Grows a)
    (rethrows : ∀ e, ∃ e' : Issue, f e = MonadExceptOf.throw e' ∧ e'.tag = e.tag) :
    Grows (MonadExcept.tryCatch a f) :=
  tryCatch h rethrows

theorem mapM {f : α → EvalM β} (xs : List α) (h : ∀ x ∈ xs, Grows (f x)) : Grows (xs.mapM f) := by
  induction xs with
  | nil => simpa only [List.mapM_nil] using Grows.pure _
  | cons x rest ih =>
    simp only [List.mapM_cons]
    refine Grows.bind (h x List.mem_cons_self) fun v => ?_
    exact Grows.bind (ih fun y m => h y (List.mem_cons_of_mem _ m)) fun _ => Grows.pure _

theorem forIn {f : α → β → EvalM (ForInStep β)} (xs : List α)
    (h : ∀ x ∈ xs, ∀ acc, Grows (f x acc)) (init : β) : Grows (ForIn.forIn xs init f) := by
  induction xs generalizing init with
  | nil => simpa only [List.forIn_nil] using Grows.pure _
  | cons x rest ih =>
    simp only [List.forIn_cons]
    refine Grows.bind (h x List.mem_cons_self init) fun step => ?_
    cases step with
    | done v => exact Grows.pure _
    | yield v => exact ih (fun y m => h y (List.mem_cons_of_mem _ m)) v

theorem visit (t : Token) (count : Nat) : Grows (Pendula.Front.visit t count) := by
  intro s k ended
  rw [visit_run] at ended
  rw [visit_run, visit_run]
  by_cases short : s < count
  · simp only [short, ite_true] at ended
    exact absurd rfl (ended _ rfl)
  · have enough : ¬ s + k < count := by omega
    simp only [short, enough, ite_false]
    show _ = Except.ok ((), s - count + k)
    rw [Nat.sub_add_comm (by omega)]

end Grows

/-! ### Helpers that do not recurse into the evaluator -/

theorem equalEntries_grows (t : Token) (xs ys : List TableEntry) : Grows (equalEntries t xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Grows.pure _
    | cons => exact Grows.bind (Grows.visit t 1) fun _ => Grows.pure _
  | cons a xs ih =>
    cases ys with
    | nil => exact Grows.bind (Grows.visit t 1) fun _ => Grows.pure _
    | cons b ys =>
      refine Grows.bind (Grows.visit t 2) fun _ => ?_
      split
      · exact ih _
      · exact Grows.pure _

theorem equalValues_grows (t : Token) (a b : Value) : Grows (equalValues t a b) := by
  induction a, b using equalValues.induct with
  | case1 a xs b ys h => simp only [equalValues, h, ite_true]; exact equalEntries_grows _ _ _
  | case2 a xs b ys h => simp only [equalValues, h]; exact Grows.pure _
  | case3 a b ih => simpa only [equalValues] using ih
  | case4 a b h1 h2 => simp only [equalValues]; exact Grows.pure _

theorem binary_grows (t : Token) (ty : Ty) (op : String) (a b : Value) :
    Grows (binary t ty op a b) := by
  unfold binary
  split
  all_goals try dsimp only
  all_goals repeat' first
    | exact Grows.pure _
    | exact Grows.throw _
    | exact equalValues_grows _ _ _
    | refine Grows.bind ?_ fun _ => ?_
    | split

theorem findEntry_grows (t : Token) (key : Int) (xs : List TableEntry) :
    Grows (findEntry t key xs) := by
  induction xs with
  | nil => exact Grows.pure _
  | cons e rest ih =>
    refine Grows.bind (Grows.visit t 1) fun _ => ?_
    split
    · exact Grows.pure _
    · split
      · exact Grows.pure _
      · exact ih

theorem removeEntry_grows (t : Token) (key : Int) (xs : List TableEntry) :
    Grows (removeEntry t key xs) := by
  induction xs with
  | nil => exact Grows.pure _
  | cons e rest ih =>
    refine Grows.bind (Grows.visit t 1) fun _ => ?_
    split
    · exact Grows.pure _
    · split
      · exact Grows.pure _
      · refine Grows.bind ih fun found => ?_
        cases found with
        | none => exact Grows.pure _
        | some _ => exact Grows.bind (Grows.visit t 1) fun _ => Grows.pure _

theorem insertEntry_grows (t : Token) (entry : TableEntry) (capacity : Nat)
    (entries : List TableEntry) : Grows (insertEntry t entry capacity entries) := by
  unfold insertEntry
  refine Grows.bind (Grows.forIn _ (fun e _ acc => ?_) _) fun r => ?_
  · refine Grows.bind (Grows.visit t 1) fun _ => ?_
    split
    · exact Grows.pure _
    · split <;> exact Grows.pure _
  · dsimp only
    repeat' first
      | exact Grows.pure _
      | exact Grows.bind (Grows.visit t _) fun _ => Grows.pure _
      | split

/-! ### The evaluator -/

mutual
theorem evaluate_grows (rt : Runtime) (depth : Nat) (locals : Values) :
    (e : K) → Grows (evaluate rt depth locals e)
  | .node t ty op args => by
    rw [evaluate.eq_def]
    dsimp only
    refine Grows.bind (Grows.visit t 1) fun _ => ?_
    split
    all_goals
      repeat' first
        | exact Grows.pure _
        | exact Grows.throw _
        | exact evaluate_grows rt depth _ _
        | exact equalValues_grows _ _ _
        | exact binary_grows _ _ _ _ _
        | exact findEntry_grows _ _ _
        | exact insertEntry_grows _ _ _ _
        | exact removeEntry_grows _ _ _
        | exact Grows.visit _ _
        | (refine Grows.mapM _ fun x _ => ?_
           obtain ⟨x, member⟩ := x
           have smaller := List.sizeOf_lt_of_mem member
           exact evaluate_grows rt depth _ x)
        | (refine Grows.forIn _ (fun x member _ => ?_) _
           try have smaller := List.sizeOf_lt_of_mem member)
        | (simp only [Std.Legacy.Range.forIn_eq_forIn_range']
           refine Grows.forIn _ (fun _ _ _ => ?_) _)
        | refine Grows.bind ?_ fun _ => ?_
        | split
    -- What is left is the call, one level deeper.
    all_goals exact invoke_grows rt _ _ _ _
termination_by e => (depth, 0, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
      subst_vars
      first
        | (simp only [Tree.node.sizeOf_spec]; omega)
        | (have h := List.sizeOf_lt_of_mem (mem_of_lookup_zip ‹_›)
           simp only [Tree.node.sizeOf_spec, List.cons.sizeOf_spec]; omega)
        | (simp only [Tree.node.sizeOf_spec, List.cons.sizeOf_spec]; omega)

theorem checkClauses_grows (rt : Runtime) (depth : Nat) (site : Token) (decl : Decl Ty)
    (locals : Values) (pre : Bool) : Grows (checkClauses rt depth site decl locals pre) := by
  rw [checkClauses]
  refine Grows.bind (Grows.forIn _ (fun c _ _ => ?_) _) fun _ => Grows.pure _
  repeat' first
    | exact Grows.pure _
    | exact Grows.throw _
    | exact evaluate_grows rt depth _ _
    | refine Grows.caught (evaluate_grows rt depth _ _) (fun e => ?_)
    | exact ⟨_, rfl, rfl⟩
    | refine Grows.bind ?_ fun _ => ?_
    | split
termination_by (depth, 1, 0)

theorem invoke_grows (rt : Runtime) (depth : Nat) (site : Token) (decl : Decl Ty)
    (args : List Value) : Grows (invoke rt depth site decl args) := by
  rw [invoke]
  repeat' first
    | exact Grows.pure _
    | exact Grows.throw _
    | exact evaluate_grows rt depth _ _
    | exact checkClauses_grows rt depth _ _ _ _
    | refine Grows.caught (evaluate_grows rt depth _ _) (fun e => ?_)
    | exact ⟨_, rfl, rfl⟩
    | refine Grows.bind ?_ fun _ => ?_
    | split
termination_by (depth, 2, 0)
end

end Pendula.Front

namespace Pendula.Proof

open Pendula.Front

/-- The answer of a run, without the fuel that is left. -/
def answer {α : Type} (r : Except Issue (α × Nat)) : Except Issue α := r.map (·.1)

/-- Once some fuel is enough, every other amount that is enough gives the same answer. -/
def Settled {α : Type} (run : Nat → Except Issue (α × Nat)) : Prop :=
  ∀ f g, Ended (answer (run f)) → Ended (answer (run g)) → answer (run f) = answer (run g)

/-- A program that grows with its fuel, and whose `depth` is invisible from the fuel up, is
settled when both are the fuel. -/
private theorem settled {α : Type} (program : Nat → EvalM α)
    (same : ∀ n d d', n ≤ d → n ≤ d' → Same n (program d) (program d'))
    (grows : ∀ depth, Grows (program depth)) : Settled fun fuel => (program fuel).run fuel := by
  have larger : ∀ f g, f ≤ g → Ended (answer ((program f).run f)) →
      answer ((program g).run g) = answer ((program f).run f) := by
    intro f g le ended
    have depth := ((same f f g (Nat.le_refl _) le) f (Nat.le_refl _)).1
    have run : Ended ((program g).run f) := by
      intro e stopped
      rw [← depth] at stopped
      exact ended e (by rw [stopped]; rfl)
    have moved := grows g f (g - f) run
    rw [Nat.add_sub_cancel' le, ← depth] at moved
    rw [moved]
    cases (program f).run f <;> rfl
  intro f g first second
  rcases Nat.le_total f g with le | le
  · exact (larger f g le first).symm
  · exact larger g f le second

theorem readPre_settled (unit : UnitK) (d : Decl Ty) (args : List Value) :
    Settled (readPre unit d args) :=
  settled (fun depth => checkClauses (runtime unit) depth d.name d (bound d args) true)
    (fun n e e' h h' => checkClauses_same _ n e e' h h' _ _ _ _)
    (fun depth => checkClauses_grows _ depth _ _ _ _)

theorem readPost_settled (unit : UnitK) (d : Decl Ty) (args : List Value) (result : Value) :
    Settled (readPost unit d args result) :=
  settled (fun depth =>
      checkClauses (runtime unit) depth d.name d (("result", result) :: bound d args) false)
    (fun n e e' h h' => checkClauses_same _ n e e' h h' _ _ _ _)
    (fun depth => checkClauses_grows _ depth _ _ _ _)

theorem invoke_settled (unit : UnitK) (d : Decl Ty) (args : List Value) :
    Settled fun fuel => (invoke (runtime unit) fuel d.name d args).run fuel :=
  settled (fun depth => invoke (runtime unit) depth d.name d args)
    (fun n e e' h h' => invoke_same _ n e e' h h' _ _ _)
    (fun depth => invoke_grows _ depth _ _ _)

end Pendula.Proof
