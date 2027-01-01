import Pendula.Eval

/-!
What Lean can now prove about the K/2 evaluator.

The main results: a successful run never gains fuel, and the `depth` argument,
added only so that Lean accepts the recursion, never changes a result as long as
it is at least the fuel. Every entry point passes its fuel as `depth`.
-/

set_option autoImplicit false

namespace Pendula.Front

/-- From any fuel up to `n`, `a` and `b` behave the same, and `a` never gains fuel. -/
def Same {α : Type} (n : Nat) (a b : EvalM α) : Prop :=
  ∀ s ≤ n, a.run s = b.run s ∧ ∀ v left, a.run s = .ok (v, left) → left ≤ s

namespace Same

variable {α β : Type} {n : Nat}

theorem pure (v : α) : Same n (Pure.pure v) (Pure.pure v) := by
  intro s _
  refine ⟨rfl, fun w left done => ?_⟩
  cases done
  exact Nat.le_refl _

theorem throw (e : Issue) : Same (α := α) n (MonadExceptOf.throw e) (MonadExceptOf.throw e) := by
  intro s _
  exact ⟨rfl, fun _ _ done => by cases done⟩

theorem mono {m : Nat} {a b : EvalM α} (h : Same n a b) (le : m ≤ n) : Same m a b :=
  fun s hs => h s (Nat.le_trans hs le)

theorem bind {a b : EvalM α} {f g : α → EvalM β} (h : Same n a b)
    (k : ∀ v, Same n (f v) (g v)) : Same n (a >>= f) (b >>= g) := by
  intro s hs
  obtain ⟨eq, spent⟩ := h s hs
  simp only [StateT.run_bind, ← eq]
  cases first : a.run s with
  | error e => exact ⟨rfl, fun _ _ done => by cases done⟩
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    have midLe := spent v mid first
    obtain ⟨eq', spent'⟩ := k v mid (Nat.le_trans midLe hs)
    exact ⟨eq', fun w left done => Nat.le_trans (spent' w left done) midLe⟩

end Same

theorem visit_run (t : Token) (count s : Nat) :
    (visit t count).run s =
      if s < count then .error (t.issue "EVAL_LIMIT" "budget d'évaluation épuisé")
      else .ok ((), s - count) := by
  unfold visit
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split <;> rfl

/-- After spending `count`, the rest only has to agree on what is left. -/
theorem Same.visit {β : Type} {n count : Nat} (t : Token) {f g : Unit → EvalM β}
    (k : count ≤ n → Same (n - count) (f ()) (g ())) :
    Same n (Pendula.Front.visit t count >>= f) (Pendula.Front.visit t count >>= g) := by
  intro s hs
  simp only [StateT.run_bind, visit_run]
  by_cases h : s < count
  · simp only [h, ite_true]
    exact ⟨rfl, fun _ _ done => by cases done⟩
  · simp only [h, ite_false]
    obtain ⟨eq, spent⟩ := k (by omega) (s - count) (by omega)
    exact ⟨eq, fun w left done => Nat.le_trans (spent w left done) (Nat.sub_le _ _)⟩

theorem Same.tryCatch {α : Type} {n : Nat} {a b : EvalM α} {f g : Issue → EvalM α}
    (h : Same n a b) (k : ∀ e, Same n (f e) (g e)) :
    Same n (MonadExceptOf.tryCatch a f) (MonadExceptOf.tryCatch b g) := by
  intro s hs
  obtain ⟨eq, spent⟩ := h s hs
  have unfoldCatch : ∀ (x : EvalM α) (y : Issue → EvalM α),
      (MonadExceptOf.tryCatch x y : EvalM α).run s =
        match x.run s with
        | .ok r => .ok r
        | .error e => (y e).run s := by
    intro x y
    show Except.tryCatch (x s) (fun e => y e s) = _
    cases h : x s <;> simp [Except.tryCatch, StateT.run, h]
  simp only [unfoldCatch, ← eq]
  cases first : a.run s with
  | ok r =>
    exact ⟨rfl, fun w left done => spent w left (by rw [first]; exact done)⟩
  | error e => exact k e s hs

theorem Same.mapM {α β : Type} {n : Nat} {f g : α → EvalM β} (xs : List α)
    (h : ∀ x ∈ xs, Same n (f x) (g x)) : Same n (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => simpa only [List.mapM_nil] using Same.pure _
  | cons x rest ih =>
    simp only [List.mapM_cons]
    refine Same.bind (h x List.mem_cons_self) fun v => ?_
    exact Same.bind (ih fun y m => h y (List.mem_cons_of_mem _ m)) fun _ => Same.pure _

theorem Same.forIn {α β : Type} {n : Nat} {f g : α → β → EvalM (ForInStep β)} (xs : List α)
    (h : ∀ x ∈ xs, ∀ acc, Same n (f x acc) (g x acc)) (init : β) :
    Same n (ForIn.forIn xs init f) (ForIn.forIn xs init g) := by
  induction xs generalizing init with
  | nil => simpa only [List.forIn_nil] using Same.pure _
  | cons x rest ih =>
    simp only [List.forIn_cons]
    refine Same.bind (h x List.mem_cons_self init) fun step => ?_
    cases step with
    | done v => exact Same.pure _
    | yield v => exact ih (fun y m => h y (List.mem_cons_of_mem _ m)) v

theorem Same.spend {n count : Nat} (t : Token) :
    Same n (Pendula.Front.visit t count) (Pendula.Front.visit t count) := by
  simpa only [bind_pure] using
    Same.visit (n := n) (count := count) t (f := Pure.pure) (g := Pure.pure) fun _ => Same.pure ()

/-! ### Helpers that do not recurse into the evaluator -/

theorem equalEntries_same (t : Token) (n : Nat) (xs ys : List TableEntry) :
    Same n (equalEntries t xs ys) (equalEntries t xs ys) := by
  induction xs generalizing ys n with
  | nil =>
    cases ys with
    | nil => exact Same.pure _
    | cons => exact Same.visit t fun _ => Same.pure _
  | cons a xs ih =>
    cases ys with
    | nil => exact Same.visit t fun _ => Same.pure _
    | cons b ys =>
      refine Same.visit t fun _ => ?_
      split
      · exact ih _ _
      · exact Same.pure _

theorem equalValues_same (t : Token) (n : Nat) (a b : Value) :
    Same n (equalValues t a b) (equalValues t a b) := by
  induction a, b using equalValues.induct with
  | case1 a xs b ys h =>
    simp only [equalValues, h, ite_true]; exact equalEntries_same _ _ _ _
  | case2 a xs b ys h =>
    simp only [equalValues, h]; exact Same.pure _
  | case3 a b ih => simpa only [equalValues] using ih
  | case4 a b h1 h2 => simp only [equalValues]; exact Same.pure _

theorem binary_same (t : Token) (ty : Ty) (op : String) (a b : Value) (n : Nat) :
    Same n (binary t ty op a b) (binary t ty op a b) := by
  unfold binary
  split
  all_goals try dsimp only
  all_goals repeat' first
    | exact Same.pure _
    | exact Same.throw _
    | exact equalValues_same _ _ _ _
    | refine Same.bind ?_ fun _ => ?_
    | split

theorem findEntry_same (t : Token) (key : Int) (xs : List TableEntry) (n : Nat) :
    Same n (findEntry t key xs) (findEntry t key xs) := by
  induction xs generalizing n with
  | nil => exact Same.pure _
  | cons e rest ih =>
    refine Same.visit t fun _ => ?_
    split
    · exact Same.pure _
    · split
      · exact Same.pure _
      · exact ih _

theorem removeEntry_same (t : Token) (key : Int) (xs : List TableEntry) (n : Nat) :
    Same n (removeEntry t key xs) (removeEntry t key xs) := by
  induction xs generalizing n with
  | nil => exact Same.pure _
  | cons e rest ih =>
    refine Same.visit t fun _ => ?_
    split
    · exact Same.pure _
    · split
      · exact Same.pure _
      · refine Same.bind (ih _) fun found => ?_
        cases found with
        | none => exact Same.pure _
        | some _ => exact Same.visit t fun _ => Same.pure _

theorem insertEntry_same (t : Token) (entry : TableEntry) (capacity : Nat)
    (entries : List TableEntry) (n : Nat) :
    Same n (insertEntry t entry capacity entries) (insertEntry t entry capacity entries) := by
  unfold insertEntry
  refine Same.bind (Same.forIn _ (fun e _ acc => ?_) _) fun r => ?_
  · refine Same.visit t fun _ => ?_
    split
    · exact Same.pure _
    · split <;> exact Same.pure _
  · dsimp only
    repeat' first
      | exact Same.pure _
      | exact Same.visit t fun _ => Same.pure _
      | split

/-! ### The evaluator -/

mutual
theorem evaluate_same (rt : Runtime) (n d d' : Nat) (hd : n ≤ d) (hd' : n ≤ d')
    (locals : Values) : (e : K) → Same n (evaluate rt d locals e) (evaluate rt d' locals e)
  | .node t ty op args => by
    rw [evaluate.eq_def, evaluate.eq_def]
    dsimp only
    refine Same.visit t fun spent => ?_
    split
    all_goals
      repeat' first
        | exact Same.pure _
        | exact Same.throw _
        | exact evaluate_same rt _ d d' (by omega) (by omega) _ _
        | exact equalValues_same _ _ _ _
        | exact binary_same _ _ _ _ _ _
        | exact findEntry_same _ _ _ _
        | exact insertEntry_same _ _ _ _ _
        | exact removeEntry_same _ _ _ _
        | exact Same.spend _
        | (refine Same.mapM _ fun x _ => ?_
           obtain ⟨x, member⟩ := x
           have smaller := List.sizeOf_lt_of_mem member
           exact evaluate_same rt _ d d' (by omega) (by omega) _ x)
        | (refine Same.forIn _ (fun x member _ => ?_) _
           try have smaller := List.sizeOf_lt_of_mem member)
        | (simp only [Std.Legacy.Range.forIn_eq_forIn_range']
           refine Same.forIn _ (fun _ _ _ => ?_) _)
        | refine Same.bind ?_ fun _ => ?_
        | split
    -- What is left is the call. `visit` spent at least 1, so `1 ≤ n ≤ d`: neither
    -- side can be out of depth, and both go on with one level less.
    all_goals first
      | omega
      | exact invoke_same rt _ _ _ (by omega) (by omega) _ _ _
termination_by e => (d, 0, sizeOf e)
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

theorem checkClauses_same (rt : Runtime) (n d d' : Nat) (hd : n ≤ d) (hd' : n ≤ d')
    (site : Token) (decl : Decl Ty) (locals : Values) (pre : Bool) :
    Same n (checkClauses rt d site decl locals pre) (checkClauses rt d' site decl locals pre) := by
  rw [checkClauses, checkClauses]
  refine Same.bind (Same.forIn _ (fun c _ _ => ?_) _) fun _ => Same.pure _
  repeat' first
    | exact Same.pure _
    | exact Same.throw _
    | exact evaluate_same rt _ d d' hd hd' _ _
    | refine Same.tryCatch ?_ fun _ => ?_
    | refine Same.bind ?_ fun _ => ?_
    | split
termination_by (d, 1, 0)

theorem invoke_same (rt : Runtime) (n d d' : Nat) (hd : n ≤ d) (hd' : n ≤ d')
    (site : Token) (decl : Decl Ty) (args : List Value) :
    Same n (invoke rt d site decl args) (invoke rt d' site decl args) := by
  rw [invoke, invoke]
  repeat' first
    | exact Same.pure _
    | exact Same.throw _
    | exact evaluate_same rt _ d d' hd hd' _ _
    | exact checkClauses_same rt _ d d' hd hd' _ _ _ _
    | refine Same.tryCatch ?_ fun _ => ?_
    | refine Same.bind ?_ fun _ => ?_
    | split
termination_by (d, 2, 0)
end

/-! ### Consequences -/

/-- Any `depth` at least equal to the fuel gives the same result: the bound is invisible. -/
theorem invoke_depth (rt : Runtime) (fuel depth : Nat) (enough : fuel ≤ depth)
    (site : Token) (d : Decl Ty) (args : List Value) :
    (invoke rt depth site d args).run fuel = (invoke rt fuel site d args).run fuel :=
  ((invoke_same rt fuel depth fuel enough (Nat.le_refl _) site d args) fuel (Nat.le_refl _)).1

theorem evaluate_depth (rt : Runtime) (fuel depth : Nat) (enough : fuel ≤ depth)
    (locals : Values) (e : K) :
    (evaluate rt depth locals e).run fuel = (evaluate rt fuel locals e).run fuel :=
  ((evaluate_same rt fuel depth fuel enough (Nat.le_refl _) locals e) fuel (Nat.le_refl _)).1

/-- A call never hands back more fuel than it received. -/
theorem invoke_fuel_le {rt : Runtime} {depth fuel left : Nat} {site : Token} {d : Decl Ty}
    {args : List Value} {v : Value} (enough : fuel ≤ depth)
    (done : (invoke rt depth site d args).run fuel = .ok (v, left)) : left ≤ fuel :=
  ((invoke_same rt fuel depth depth enough enough site d args) fuel (Nat.le_refl _)).2 v left done

theorem runWithFuel_fuel_le {u : UnitK} {name : String} {args : List String} {fuel left : Nat}
    {v : Value} (done : u.runWithFuel name args fuel = .ok (v, left)) : left ≤ fuel := by
  unfold UnitK.runWithFuel UnitK.prepareRun at done
  split at done
  · simp only [bind, Except.bind, pure, Except.pure] at done
    split at done
    · cases done
    · rename_i run prepared
      split at prepared
      · cases prepared
      · cases prepared
        dsimp only at done
        split at done
        · cases done
        · exact invoke_fuel_le (Nat.le_refl _) done
  · cases done

/-- With no fuel, nothing is evaluated: the answer is a refusal. -/
theorem evaluate_no_fuel (rt : Runtime) (depth : Nat) (locals : Values) (t : Token) (ty : Ty)
    (op : Op) (args : List K) :
    (evaluate rt depth locals (.node t ty op args)).run 0 =
      .error (t.issue "EVAL_LIMIT" "budget d'évaluation épuisé") := by
  rw [evaluate.eq_def]
  dsimp only
  simp only [StateT.run_bind, visit_run]
  rfl

/-- A literal costs exactly one unit of fuel. -/
theorem evaluate_number (rt : Runtime) (depth fuel : Nat) (locals : Values) (t : Token) (ty : Ty)
    (x : Int) :
    (evaluate rt depth locals (.node t ty (.number x) [])).run (fuel + 1) =
      .ok (.num x, fuel) := by
  rw [evaluate.eq_def]
  dsimp only
  simp only [StateT.run_bind, visit_run]
  rfl

theorem evaluate_boolean (rt : Runtime) (depth fuel : Nat) (locals : Values) (t : Token) (ty : Ty)
    (b : Bool) :
    (evaluate rt depth locals (.node t ty (.boolean b) [])).run (fuel + 1) =
      .ok (.truth b, fuel) := by
  rw [evaluate.eq_def]
  dsimp only
  simp only [StateT.run_bind, visit_run]
  rfl

/-- Negating a boolean literal costs two units and gives its negation. -/
theorem evaluate_negate_literal (rt : Runtime) (depth fuel : Nat) (locals : Values)
    (t u : Token) (ty ty' : Ty) (b : Bool) :
    (evaluate rt depth locals (.node t ty .negate [.node u ty' (.boolean b) []])).run (fuel + 2) =
      .ok (.truth (!b), fuel) := by
  have inner := evaluate_boolean rt depth fuel locals u ty' b
  have outer : ¬ fuel + 2 < 1 := by omega
  rw [evaluate.eq_def]
  dsimp only
  simp only [StateT.run_bind, visit_run, outer, ite_false]
  show ((evaluate rt depth locals (.node u ty' (.boolean b) [])).run (fuel + 1) >>= _) = _
  rw [inner]
  rfl

/-! ### The equality used by the evaluator is equality -/

mutual
theorem Value.beq_eq : (a b : Value) → Value.beq a b = true → a = b
  | .num _, b, h => by cases b <;> simp_all [Value.beq]
  | .truth _, b, h => by cases b <;> simp_all [Value.beq]
  | .vector _, b, h => by cases b <;> simp_all [Value.beq]
  | .failure _, b, h => by cases b <;> simp_all [Value.beq]
  | .table _ xs, b, h => by
    cases b <;> simp [Value.beq] at h
    rename_i other ys
    have entries : ∀ xs ys : List TableEntry, (xs == ys) = true → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys <;> first | rfl | exact absurd h Bool.false_ne_true
      | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => exact absurd h Bool.false_ne_true
        | cons y ys =>
          have both : ((x == y) && (xs == ys)) = true := h
          rw [Bool.and_eq_true] at both
          have head : x = y := by
            obtain ⟨k, q, h'⟩ := x
            obtain ⟨k', q', h''⟩ := y
            have fields : (k == k' && (q == q' && h' == h'')) = true := both.1
            simp at fields
            simp [fields]
          rw [head, ih ys both.2]
    rw [h.1, entries _ _ h.2]
  | .record _ xs, b, h => by
    cases b <;> simp [Value.beq] at h
    rw [h.1, Value.beqFields_eq xs _ h.2]
  | .success a, b, h => by
    cases b <;> simp [Value.beq] at h
    rw [Value.beq_eq a _ h]

theorem Value.beqFields_eq : (a b : List (String × Value)) → Value.beqFields a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Value.beqFields]
  | (k, v) :: xs, b, h => by
    cases b with
    | nil => simp [Value.beqFields] at h
    | cons head ys =>
      obtain ⟨l, w⟩ := head
      simp [Value.beqFields] at h
      rw [h.1.1, Value.beq_eq v w h.1.2, Value.beqFields_eq xs ys h.2]
end

/-- A clause holds only if the evaluator produced the value `true` itself. -/
theorem Value.eq_of_beq_truth {v : Value} {b : Bool} (h : (v == .truth b) = true) : v = .truth b :=
  Value.beq_eq _ _ h

end Pendula.Front
