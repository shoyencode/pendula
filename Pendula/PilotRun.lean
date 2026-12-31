import Pendula.Proof.Pilot
import Pendula.EvalLemmas

/-!
What a **successful** run of the pilot's evaluator tells us, one lemma per step.

The three links of `PilotSoundness.lean` all start from "this call of the pilot
returned". These lemmas turn that into facts about the parts of the program that
ran. Nothing here depends on a particular function of the pilot. They say nothing
about refusals, fuel or depth: a link only needs what a success implies.

They go through equation lemmas because the kernel cannot reduce the evaluator,
which is defined by well-founded recursion.
-/

set_option autoImplicit false

namespace Pendula.Front

/-! ### Sequencing -/

/-- A sequence that succeeded: its first part did, then the rest. For `EvalM` and `Work`. -/
theorem run_bind_ok {σ ε α β : Type} {a : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s s' : σ} {v : β} (h : (a >>= f).run s = .ok (v, s')) :
    ∃ x m, a.run s = .ok (x, m) ∧ (f x).run m = .ok (v, s') := by
  rw [StateT.run_bind] at h
  cases first : a.run s with
  | error e => rw [first] at h; cases h
  | ok pair =>
    rw [first] at h
    exact ⟨pair.1, pair.2, rfl, h⟩

/-- `pure` returns its value and leaves the state alone. -/
theorem run_pure_ok {σ ε α : Type} {v w : α} {s s' : σ}
    (h : (pure v : StateT σ (Except ε) α).run s = .ok (w, s')) : v = w ∧ s = s' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A refusal never succeeds. -/
theorem run_throw_ok {σ ε α : Type} {e : ε} {s s' : σ} {v : α}
    (h : (throw e : StateT σ (Except ε) α).run s = .ok (v, s')) : False := by
  cases h

/-- A handler that only rethrows does not change what a success was. -/
theorem run_rethrow_ok {α : Type} {a : EvalM α} {f : Issue → EvalM α}
    (rethrows : ∀ e s s' v, (f e).run s ≠ .ok (v, s')) {s s' : Nat} {v : α}
    (h : (tryCatch a f).run s = .ok (v, s')) : a.run s = .ok (v, s') := by
  have h' : Except.tryCatch (a s) (fun e => f e s) = .ok (v, s') := h
  show a s = .ok (v, s')
  cases first : a s with
  | ok r => rw [first] at h'; exact h'
  | error e => rw [first] at h'; exact absurd h' (rethrows e s s' v)

/-! ### One lemma for each operation that the pilot uses

Each takes the success of one node and returns the successes of its children. -/

section Nodes

variable {rt : Runtime} {depth s s' : Nat} {locals : Values} {t : Token} {ty : Ty} {v : Value}

local macro "open_node " h:ident : tactic =>
  `(tactic| (rw [evaluate.eq_def] at $h:ident; dsimp only at $h:ident
             obtain ⟨_, _, _, $h:ident⟩ := run_bind_ok $h:ident))

/-- A number literal. -/
theorem eval_number {n : Int}
    (h : (evaluate rt depth locals (.node t ty (.number n) [])).run s = .ok (v, s')) :
    v = .num n := by
  open_node h
  exact (run_pure_ok h).1.symm

/-- A boolean literal. -/
theorem eval_boolean {b : Bool}
    (h : (evaluate rt depth locals (.node t ty (.boolean b) [])).run s = .ok (v, s')) :
    v = .truth b := by
  open_node h
  exact (run_pure_ok h).1.symm

/-- A name: a local value, or else a constant. -/
theorem eval_ref {name : String}
    (h : (evaluate rt depth locals (.node t ty (.ref name) [])).run s = .ok (v, s')) :
    (locals.lookup name <|> rt.constants.lookup name) = some v := by
  open_node h
  split at h
  · rename_i found eq
    rw [eq, (run_pure_ok h).1]
  · exact (run_throw_ok h).elim

/-- A call: the function exists, the arguments ran in order, then the function did. -/
theorem eval_call {name : String} {actuals : List K}
    (h : (evaluate rt depth locals (.node t ty (.call name) actuals)).run s = .ok (v, s')) :
    ∃ d values below m m' n, rt.program.find? (·.name.text == name) = some d ∧
      (actuals.mapM (evaluate rt depth locals)).run m = .ok (values, m') ∧
      (invoke rt below t d values).run m' = .ok (v, n) := by
  open_node h
  split at h
  · rename_i d found
    obtain ⟨values, m', args, h⟩ := run_bind_ok h
    rw [List.mapM_subtype (g := evaluate rt depth locals) (fun _ _ => rfl),
      List.unattach_attach] at args
    split at h
    · exact (run_throw_ok h).elim
    · exact ⟨d, values, _, _, _, _, found, args, h⟩
  · exact (run_throw_ok h).elim

/-- A record: its fields ran in order, then were put in the order of the layout. -/
theorem eval_record {name : String} {labels : List Token} {children : List K}
    (h : (evaluate rt depth locals (.node t ty (.record name labels) children)).run s
      = .ok (v, s')) :
    ∃ owner layout values fields m m', ty = .record owner layout ∧
      (children.mapM (evaluate rt depth locals)).run m = .ok (values, m') ∧
      orderedFields layout labels values = some fields ∧ v = .record name fields := by
  open_node h
  split at h
  · rename_i owner layout _
    obtain ⟨values, m', args, h⟩ := run_bind_ok h
    rw [List.mapM_subtype (g := evaluate rt depth locals) (fun _ _ => rfl),
      List.unattach_attach] at args
    split at h
    · rename_i fields ordered
      exact ⟨owner, layout, values, fields, _, _, rfl, args, ordered, (run_pure_ok h).1.symm⟩
    · exact (run_throw_ok h).elim
  · exact (run_throw_ok h).elim

/-- Reading a field of a record. -/
theorem eval_field {name : String} {arg : K}
    (h : (evaluate rt depth locals (.node t ty (.field name) [arg])).run s = .ok (v, s')) :
    ∃ owner fields m m', (evaluate rt depth locals arg).run m = .ok (.record owner fields, m') ∧
      fields.lookup name = some v := by
  open_node h
  obtain ⟨x, _, ran, h⟩ := run_bind_ok h
  split at h
  · rename_i owner fields
    split at h
    · rename_i w found
      exact ⟨owner, fields, _, _, ran, by rw [found, (run_pure_ok h).1]⟩
    · exact (run_throw_ok h).elim
  · exact (run_throw_ok h).elim

/-- A binary operation. Only `implies` can skip its right side. -/
theorem eval_binary {symbol : String} {a b : K}
    (h : (evaluate rt depth locals (.node t ty (.binary symbol) [a, b])).run s = .ok (v, s')) :
    ∃ left m m', (evaluate rt depth locals a).run m = .ok (left, m') ∧
      ((symbol = "implies" ∧ left = .truth false ∧ v = .truth true) ∨
        ∃ right n n', (evaluate rt depth locals b).run m' = .ok (right, n) ∧
          (binary t ty symbol left right).run n = .ok (v, n')) := by
  open_node h
  obtain ⟨left, _, ran, h⟩ := run_bind_ok h
  refine ⟨left, _, _, ran, ?_⟩
  split at h
  · rename_i short
    rw [Bool.and_eq_true] at short
    exact .inl ⟨eq_of_beq short.1, Value.beq_eq _ _ short.2, (run_pure_ok h).1.symm⟩
  · obtain ⟨right, _, ran', h⟩ := run_bind_ok h
    exact .inr ⟨right, _, _, ran', h⟩

/-- `not`. -/
theorem eval_negate {x : K}
    (h : (evaluate rt depth locals (.node t ty .negate [x])).run s = .ok (v, s')) :
    ∃ b m m', (evaluate rt depth locals x).run m = .ok (.truth b, m') ∧ v = .truth (!b) := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  · exact ⟨_, _, _, ran, (run_pure_ok h).1.symm⟩
  · exact (run_throw_ok h).elim

/-- `as_int` changes the type only. -/
theorem eval_widen {x : K}
    (h : (evaluate rt depth locals (.node t ty .widen [x])).run s = .ok (v, s')) :
    ∃ m m', (evaluate rt depth locals x).run m = .ok (v, m') := by
  open_node h
  exact ⟨_, _, h⟩

/-- `if`: only the chosen side ran. -/
theorem eval_branch {guard yes no : K}
    (h : (evaluate rt depth locals (.node t ty .branch [guard, yes, no])).run s = .ok (v, s')) :
    ∃ b m m' n n', (evaluate rt depth locals guard).run m = .ok (.truth b, m') ∧
      (evaluate rt depth locals (if b then yes else no)).run n = .ok (v, n') := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  · rename_i b
    cases b <;> exact ⟨_, _, _, _, _, ran, h⟩
  · exact (run_throw_ok h).elim

/-- `let`: the value, then the body with that name in front. -/
theorem eval_bind {name : String} {value body : K}
    (h : (evaluate rt depth locals (.node t ty (.bind name) [value, body])).run s = .ok (v, s')) :
    ∃ x m m' n n', (evaluate rt depth locals value).run m = .ok (x, m') ∧
      (evaluate rt depth ((name, x) :: locals) body).run n = .ok (v, n') := by
  open_node h
  obtain ⟨x, _, ran, h⟩ := run_bind_ok h
  exact ⟨x, _, _, _, _, ran, h⟩

/-- A loop keeps every property that one turn keeps. `P i x` reads: after `i` turns, `x`. -/
private theorem loop_invariant {body : Nat → Value → EvalM (ForInStep Value)}
    {P : Nat → Value → Prop}
    (turn : ∀ i x m m' next, P i x → (body i x).run m = .ok (next, m') →
      ∃ y, next = .yield y ∧ P (i + 1) y) :
    ∀ (count start m m' : Nat) (x out : Value), P start x →
      (ForIn.forIn (List.range' start count) x body).run m = .ok (out, m') →
      P (start + count) out := by
  intro count
  induction count with
  | zero =>
    intro start m m' x out holds h
    rw [List.range'_zero, List.forIn_nil] at h
    rw [← (run_pure_ok h).1]
    exact holds
  | succ count ih =>
    intro start m m' x out holds h
    rw [List.range'_succ, List.forIn_cons] at h
    obtain ⟨step, mid, ran, h⟩ := run_bind_ok h
    obtain ⟨y, rfl, next⟩ := turn _ _ _ _ _ holds ran
    have done := ih (start + 1) _ _ _ _ next h
    rwa [Nat.add_assoc, Nat.add_comm 1] at done

/-- `iterate`: an invariant true at the start and kept by each turn holds at the end. -/
theorem eval_iterate {index state : Token} {count initial step : K} (P : Int → Nat → Value → Prop)
    (h : (evaluate rt depth locals
      (.node t ty (.iterate index state) [count, initial, step])).run s = .ok (v, s'))
    (start : ∀ n x m m' k k', (evaluate rt depth locals count).run m = .ok (.num n, m') →
      (evaluate rt depth locals initial).run k = .ok (x, k') → P n 0 x)
    (turn : ∀ n i x y m m', i < n.toNat → P n i x →
      (evaluate rt depth ((index.text, .num (Int.ofNat i)) :: (state.text, x) :: locals) step).run m
        = .ok (y, m') → P n (i + 1) y) :
    ∃ n : Int, 0 ≤ n ∧ (∃ m m', (evaluate rt depth locals count).run m = .ok (.num n, m')) ∧
      P n n.toNat v := by
  open_node h
  obtain ⟨c, _, counted, h⟩ := run_bind_ok h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  rename_i n
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  rename_i nonneg
  obtain ⟨first, _, initialised, h⟩ := run_bind_ok h
  obtain ⟨out, _, looped, h⟩ := run_bind_ok h
  rw [← (run_pure_ok h).1]
  refine ⟨n, by omega, ⟨_, _, counted⟩, ?_⟩
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at looped
  have size : ([:n.toNat] : Std.Legacy.Range).size = n.toNat := by simp [Std.Legacy.Range.size]
  rw [size] at looped
  have done := loop_invariant (P := fun i x => i ≤ n.toNat → P n i x)
    (body := _) (fun i x m m' next holds ran => by
      obtain ⟨_, _, _, ran⟩ := run_bind_ok ran
      obtain ⟨y, _, stepped, ran⟩ := run_bind_ok ran
      refine ⟨y, (run_pure_ok ran).1.symm, fun within => ?_⟩
      exact turn n i x y _ _ (by omega) (holds (by omega)) stepped)
    n.toNat 0 _ _ first out (fun _ => start n first _ _ _ _ counted initialised) looped
  rw [Nat.zero_add] at done
  exact done (Nat.le_refl _)

private theorem push_loop :
    ∀ (xs : List K) (init out : Array Int) (m m' : Nat),
      (ForIn.forIn xs init fun arg items => do
        let .num x ← evaluate rt depth locals arg | throw (t.issue "INTERNAL" "élément non I32")
        pure (ForInStep.yield (items.push x))).run m = .ok (out, m') →
      ∃ values : List Int, out.toList = init.toList ++ values ∧
        (xs.mapM (evaluate rt depth locals)).run m = .ok (values.map Value.num, m') := by
  intro xs
  induction xs with
  | nil =>
    intro init out m m' h
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨[], by simp, rfl⟩
  | cons a rest ih =>
    intro init out m m' h
    rw [List.forIn_cons] at h
    obtain ⟨step, mid, ran, h⟩ := run_bind_ok h
    obtain ⟨y, after, first, ran⟩ := run_bind_ok ran
    split at ran
    · rename_i x
      obtain ⟨eq, rfl⟩ := run_pure_ok ran
      subst eq
      obtain ⟨values, list, tail⟩ := ih _ _ _ _ h
      refine ⟨x :: values, by simpa using list, ?_⟩
      rw [List.mapM_cons, StateT.run_bind, first]
      change (rest.mapM (evaluate rt depth locals) >>= fun xs =>
        pure (Value.num x :: xs)).run after = _
      rw [StateT.run_bind, tail]
      rfl
    · exact (run_throw_ok ran).elim

/-- A vector literal: its elements ran in order and are all numbers. -/
theorem eval_vectorLiteral {args : List K}
    (h : (evaluate rt depth locals (.node t ty .vectorLiteral args)).run s = .ok (v, s')) :
    ∃ values : List Int, values.length ≤ maxVectorItems ∧ v = .vector values.toArray ∧
      ∃ m m', (args.mapM (evaluate rt depth locals)).run m = .ok (values.map Value.num, m') := by
  open_node h
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  rename_i short
  obtain ⟨items, _, looped, h⟩ := run_bind_ok h
  obtain ⟨values, list, ran⟩ := push_loop _ _ _ _ _ looped
  rw [Array.toList_empty, List.nil_append] at list
  refine ⟨values, ?_, ?_, _, _, ran⟩
  · have sameLength : ∀ (xs : List K) (m m' : Nat) (ys : List Value),
        (xs.mapM (evaluate rt depth locals)).run m = .ok (ys, m') → ys.length = xs.length := by
      intro xs
      induction xs with
      | nil => intro m m' ys h; cases h; rfl
      | cons a rest ih =>
        intro m m' ys h
        rw [List.mapM_cons] at h
        obtain ⟨_, _, _, h⟩ := run_bind_ok h
        obtain ⟨_, _, tail, h⟩ := run_bind_ok h
        rw [← (run_pure_ok h).1]
        simp [ih _ _ _ tail]
    have length := sameLength _ _ _ _ ran
    rw [List.length_map] at length
    omega
  · rw [← (run_pure_ok h).1, ← list, Array.toArray_toList]

/-- The length of a vector. -/
theorem eval_vectorLength {a : K}
    (h : (evaluate rt depth locals (.node t ty .vectorLength [a])).run s = .ok (v, s')) :
    ∃ items m m', (evaluate rt depth locals a).run m = .ok (.vector items, m') ∧
      v = .num (Int.ofNat items.size) := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  · exact ⟨_, _, _, ran, (run_pure_ok h).1.symm⟩
  · exact (run_throw_ok h).elim

/-- Reading one element: the index is in bounds. -/
theorem eval_vectorGet {a b : K}
    (h : (evaluate rt depth locals (.node t ty .vectorGet [a, b])).run s = .ok (v, s')) :
    ∃ items i x m m' n n', (evaluate rt depth locals a).run m = .ok (.vector items, m') ∧
      (evaluate rt depth locals b).run n = .ok (.num i, n') ∧ 0 ≤ i ∧
      items[i.toNat]? = some x ∧ v = .num x := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  obtain ⟨z, _, ran', h⟩ := run_bind_ok h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  split at h
  · rename_i x found
    exact ⟨_, _, x, _, _, _, _, ran, ran', by omega, found, (run_pure_ok h).1.symm⟩
  · exact (run_throw_ok h).elim

/-- Adding one element at the end. -/
theorem eval_vectorPush {a b : K}
    (h : (evaluate rt depth locals (.node t ty .vectorPush [a, b])).run s = .ok (v, s')) :
    ∃ items x m m' n n', (evaluate rt depth locals a).run m = .ok (.vector items, m') ∧
      (evaluate rt depth locals b).run n = .ok (.num x, n') ∧ items.size < maxVectorItems ∧
      v = .vector (items.push x) := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  obtain ⟨z, _, ran', h⟩ := run_bind_ok h
  split at h
  rotate_left
  · exact (run_throw_ok h).elim
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  exact ⟨_, _, _, _, _, _, ran, ran', by omega, (run_pure_ok h).1.symm⟩

/-- `ok(x)`. -/
theorem eval_success {x : K}
    (h : (evaluate rt depth locals (.node t ty .success [x])).run s = .ok (v, s')) :
    ∃ w m m', (evaluate rt depth locals x).run m = .ok (w, m') ∧ v = .success w := by
  open_node h
  obtain ⟨w, _, ran, h⟩ := run_bind_ok h
  exact ⟨w, _, _, ran, (run_pure_ok h).1.symm⟩

/-- `error(reason)`. -/
theorem eval_failure {reason : String}
    (h : (evaluate rt depth locals (.node t ty (.failure reason) [])).run s = .ok (v, s')) :
    v = .failure reason := by
  open_node h
  exact (run_pure_ok h).1.symm

/-- `case`: either the success branch with the value bound, or the branch of the reason. -/
theorem eval_cases {name : String} {errors : List String} {subject success : K}
    {branches : List K}
    (h : (evaluate rt depth locals
      (.node t ty (.cases name errors) (subject :: success :: branches))).run s = .ok (v, s')) :
    (∃ x m m' n n', (evaluate rt depth locals subject).run m = .ok (.success x, m') ∧
        (evaluate rt depth ((name, x) :: locals) success).run n = .ok (v, n')) ∨
      ∃ reason body m m' n n', (evaluate rt depth locals subject).run m = .ok (.failure reason, m') ∧
        (errors.zip branches).lookup reason = some body ∧
        (evaluate rt depth locals body).run n = .ok (v, n') := by
  open_node h
  obtain ⟨y, _, ran, h⟩ := run_bind_ok h
  split at h
  · exact .inl ⟨_, _, _, _, _, ran, h⟩
  · split at h
    · exact (run_throw_ok h).elim
    · rename_i body found
      exact .inr ⟨_, body, _, _, _, _, ran, found, h⟩
  · exact (run_throw_ok h).elim

end Nodes

/-! ### Operators -/

section Operators

variable {t : Token} {ty : Ty} {v : Value} {s s' : Nat}

local macro "open_binary " h:ident : tactic =>
  `(tactic| (unfold binary at $h:ident
             split at $h:ident
             all_goals first
               | contradiction
               | (rename_i eq; simp at eq; done)
               | exact (run_throw_ok $h).elim
               | skip))

/-- `and` succeeds only on two booleans. -/
theorem binary_and {a b : Value} (h : (binary t ty "and" a b).run s = .ok (v, s')) :
    ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (x && y) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `or` succeeds only on two booleans. -/
theorem binary_or {a b : Value} (h : (binary t ty "or" a b).run s = .ok (v, s')) :
    ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (x || y) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `implies` that did not stop at its left side. -/
theorem binary_implies {a b : Value} (h : (binary t ty "implies" a b).run s = .ok (v, s')) :
    ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (!x || y) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `<` compares two numbers. -/
theorem binary_lt {a b : Value} (h : (binary t ty "<" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x < y)) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `<=` compares two numbers. -/
theorem binary_le {a b : Value} (h : (binary t ty "<=" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x ≤ y)) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `>` compares two numbers. -/
theorem binary_gt {a b : Value} (h : (binary t ty ">" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x > y)) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- `>=` compares two numbers. -/
theorem binary_ge {a b : Value} (h : (binary t ty ">=" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x ≥ y)) := by
  open_binary h
  exact ⟨_, _, rfl, rfl, (run_pure_ok h).1.symm⟩

/-- An addition that succeeded did not overflow. -/
theorem binary_add {a b : Value} (h : (binary t ty "+" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .num (x + y) ∧
      (ty.isI32 = true → fitsI32 (x + y) = true) := by
  cases a
  case num x =>
    cases b
    case num y =>
      refine ⟨x, y, rfl, rfl, ?_⟩
      change (if (ty.isI32 && !fitsI32 (x + y)) = true then
          (throw (t.issue "OVERFLOW" s!"{x} {"+"} {y}") : EvalM Unit) >>= fun _ => pure (Value.num (x + y))
        else pure (Value.num (x + y))).run s = .ok (v, s') at h
      split at h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
        exact (run_throw_ok bad).elim
      · rename_i fits
        exact ⟨(run_pure_ok h).1.symm, fun isI32 => by simpa [isI32] using fits⟩
    all_goals exact (run_throw_ok h).elim
  all_goals exact (run_throw_ok h).elim

/-- A subtraction that succeeded did not overflow. -/
theorem binary_sub {a b : Value} (h : (binary t ty "-" a b).run s = .ok (v, s')) :
    ∃ x y, a = .num x ∧ b = .num y ∧ v = .num (x - y) ∧
      (ty.isI32 = true → fitsI32 (x - y) = true) := by
  cases a
  case num x =>
    cases b
    case num y =>
      refine ⟨x, y, rfl, rfl, ?_⟩
      change (if (ty.isI32 && !fitsI32 (x - y)) = true then
          (throw (t.issue "OVERFLOW" s!"{x} {"-"} {y}") : EvalM Unit) >>= fun _ => pure (Value.num (x - y))
        else pure (Value.num (x - y))).run s = .ok (v, s') at h
      split at h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
        exact (run_throw_ok bad).elim
      · rename_i fits
        exact ⟨(run_pure_ok h).1.symm, fun isI32 => by simpa [isI32] using fits⟩
    all_goals exact (run_throw_ok h).elim
  all_goals exact (run_throw_ok h).elim

/-- `=`, for values without tables: `plain` holds by `rfl` for numbers, booleans and
vectors. `Value.beq_eq` and `Value.beq_refl` then relate the answer to equality. -/
theorem binary_equal {a b : Value} (plain : equalValues t a b = pure (a == b))
    (h : (binary t ty "=" a b).run s = .ok (v, s')) : v = .truth (a == b) := by
  open_binary h
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  rw [plain] at ran
  rw [← (run_pure_ok h).1, (run_pure_ok ran).1]

/-- `!=`, for values without tables: `plain` holds by `rfl` for numbers, booleans and
vectors. `Value.beq_eq` and `Value.beq_refl` then relate the answer to equality. -/
theorem binary_differ {a b : Value} (plain : equalValues t a b = pure (a == b))
    (h : (binary t ty "!=" a b).run s = .ok (v, s')) : v = .truth (!(a == b)) := by
  open_binary h
  obtain ⟨answer, _, ran, h⟩ := run_bind_ok h
  rw [plain] at ran
  rw [← (run_pure_ok h).1, (run_pure_ok ran).1]

end Operators

/-! ### Contracts and calls -/

/-- A successful check of the clauses: each clause of that side evaluated to `true`. -/
theorem checkClauses_ok {rt : Runtime} {depth : Nat} {site : Token} {d : Decl Ty} {locals : Values}
    {pre : Bool} {s s' : Nat}
    (h : (checkClauses rt depth site d locals pre).run s = .ok ((), s')) :
    ∀ c ∈ d.clauses, c.pre = pre →
      ∃ m m', (evaluate rt depth locals c.expr).run m = .ok (.truth true, m') := by
  rw [checkClauses] at h
  obtain ⟨_, _, loop, _⟩ := run_bind_ok h
  clear h
  revert s loop
  induction d.clauses with
  | nil => simp
  | cons c rest ih =>
    intro s loop
    rw [List.forIn_cons] at loop
    obtain ⟨step, mid, first, loop⟩ := run_bind_ok loop
    have this : step = .yield PUnit.unit ∧ (c.pre = pre →
        ∃ m m', (evaluate rt depth locals c.expr).run m = .ok (.truth true, m')) := by
      split at first
      · rename_i side
        obtain ⟨actual, _, ran, first⟩ := run_bind_ok first
        have ran := run_rethrow_ok (fun e a b w done => by
          split at done <;> exact run_throw_ok done) ran
        split at first
        · rename_i holds
          have eq := Value.eq_of_beq_truth holds
          exact ⟨(run_pure_ok first).1.symm, fun _ => ⟨_, _, eq ▸ ran⟩⟩
        · obtain ⟨_, _, bad, _⟩ := run_bind_ok first
          exact (run_throw_ok bad).elim
      · rename_i side
        exact ⟨(run_pure_ok first).1.symm, fun same => absurd (beq_iff_eq.mpr same) side⟩
    obtain ⟨rfl, holds⟩ := this
    intro x member same
    rcases List.mem_cons.mp member with rfl | tail
    · exact holds same
    · exact ih loop x tail same

/-- A successful call: its `requires`, its body and its `ensures` all succeeded. -/
theorem invoke_ok {rt : Runtime} {depth : Nat} {site : Token} {d : Decl Ty} {args : List Value}
    {v : Value} {s s' : Nat} (h : (invoke rt depth site d args).run s = .ok (v, s')) :
    let locals := (d.params.map (·.1.text)).zip args
    (∀ c ∈ d.clauses, c.pre = true →
        ∃ m m', (evaluate rt depth locals c.expr).run m = .ok (.truth true, m')) ∧
      (∃ m m', (evaluate rt depth locals d.body).run m = .ok (v, m')) ∧
      ∀ c ∈ d.clauses, c.pre = false →
        ∃ m m', (evaluate rt depth (("result", v) :: locals) c.expr).run m
          = .ok (.truth true, m') := by
  intro locals
  rw [invoke] at h
  obtain ⟨_, _, pre, h⟩ := run_bind_ok h
  obtain ⟨result, _, body, h⟩ := run_bind_ok h
  have body := run_rethrow_ok (fun e a b w done => by
    split at done <;> exact run_throw_ok done) body
  obtain ⟨_, _, post, h⟩ := run_bind_ok h
  obtain ⟨rfl, _⟩ := run_pure_ok h
  exact ⟨checkClauses_ok pre, ⟨_, _, body⟩, checkClauses_ok post⟩

end Pendula.Front

namespace Pendula.Proof.Pilot

open Pendula.Front

/-- A checked argument is the value that was given. -/
private theorem checkArgument_ok {ty : Ty} {value checked : Value}
    (h : checkArgument ty value = .ok checked) : checked = value := by
  unfold checkArgument at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

private theorem mapM_checked :
    ∀ (params : List (Token × Ty)) (args values : List Value), args.length = params.length →
      (params.zip args).mapM (fun p => checkArgument p.1.2 p.2) = .ok values → values = args := by
  intro params
  induction params with
  | nil =>
    intro args values arity h
    cases args with
    | nil => cases h; rfl
    | cons => cases arity
  | cons p params ih =>
    intro args values arity h
    cases args with
    | nil => cases arity
    | cons a args =>
      rw [List.zip_cons_cons, List.mapM_cons] at h
      cases first : checkArgument p.2 a with
      | error e => rw [first] at h; cases h
      | ok x =>
        cases others : (params.zip args).mapM (fun p => checkArgument p.1.2 p.2) with
        | error e => rw [first, others] at h; cases h
        | ok xs =>
          rw [first, others] at h
          cases h
          rw [checkArgument_ok first, ih args xs (by simpa using arity) others]

/-- Checked arguments are the values that were given. -/
private theorem checkArguments_ok {params : List (Token × Ty)} {args values : List Value}
    (h : checkArguments params args = .ok values) : values = args := by
  unfold checkArguments at h
  split at h
  rotate_left
  · cases h
  rename_i arity
  exact mapM_checked params args values (by simpa using arity) h

/-- The private `charge` of the pilot, restated so that proofs can open it. -/
private def charge' : Work Unit := do
  let left ← get
  if left.calls == 0 then throw "PRIMITIVE_CALLS"
  set {left with calls := left.calls - 1}

/-- The private `evaluatedWith` of the pilot, restated in the same way. -/
private def evaluatedWith' (run : Nat → Except Issue (Value × Nat)) : Work Value := do
  charge'
  let left ← get
  let fuel := min left.steps maxPilotCallSteps
  if fuel == 0 then throw "PILOT_STEPS"
  match run fuel with
  | .ok (value, remaining) =>
    set {left with steps := left.steps - (fuel - remaining)}
    return value
  | .error issue =>
    if issue.tag == "EVAL_LIMIT" && left.steps < maxPilotCallSteps then throw "PILOT_STEPS"
    throw issue.tag

/-- `called` is the restated `evaluatedWith'` on `prepareValues`. -/
private theorem called_eq (unit : UnitK) (entry : String) (args : List Value) :
    called unit entry args =
      evaluatedWith' (fun fuel => do (← prepareValues unit entry []) args fuel) := by
  rfl

/-- A call of the pilot that succeeded ran the function, on the values given, to that value. -/
theorem called_ok {unit : UnitK} {entry : String} {args : List Value} {budget left : Budget}
    {v : Value} (h : (called unit entry args).run budget = .ok (v, left)) :
    ∃ d fuel rest, unit.program.find? (fun d => !d.constant && d.name.text == entry) = some d ∧
      (invoke ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩ fuel d.name d args).run fuel
        = .ok (v, rest) := by
  rw [called_eq] at h
  unfold evaluatedWith' at h
  obtain ⟨_, _, _, h⟩ := run_bind_ok h
  obtain ⟨left', _, _, h⟩ := run_bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  split at h
  rotate_left
  · split at h
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
      exact (run_throw_ok bad).elim
    · exact (run_throw_ok h).elim
  rename_i value rest ran
  obtain ⟨_, _, _, h⟩ := run_bind_ok h
  obtain ⟨rfl, _⟩ := run_pure_ok h
  unfold prepareValues at ran
  split at ran
  rotate_left
  · cases ran
  rename_i d found
  refine ⟨d, min left'.steps maxPilotCallSteps, rest, found, ?_⟩
  change (do
    let values ← checkArguments (d.params.drop 0) args
    (invoke ⟨unit.program, unit.constants, !unit.tables.isEmpty⟩ _ d.name d
      ([] ++ values)).run _) = _ at ran
  cases checked : checkArguments (d.params.drop 0) args with
  | error e => rw [checked] at ran; cases ran
  | ok values =>
    rw [checked] at ran
    cases checkArguments_ok checked
    exact ran

end Pendula.Proof.Pilot
