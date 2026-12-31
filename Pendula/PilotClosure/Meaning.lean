import Pendula.PilotRun

/-!
What a successful evaluation **means**, without fuel or depth: `Means calls
locals e v` is read off the shape of `e`, so `simp only [Means]` unfolds it on the
literal body of a function of the pilot. `evaluate_means` says that every
successful run satisfies it. Calls are left to the relation `calls`.

It only covers the operations that the proof of `ClosureLink` meets; the others
mean `True`, which says nothing.
-/

set_option autoImplicit false

namespace Pendula.Front

/-- A successful application of a binary operation. -/
def Applies (symbol : String) (ty : Ty) (x y v : Value) : Prop :=
  ∃ t s s', (binary t ty symbol x y).run s = .ok (v, s')

mutual
def Means (calls : String → List Value → Value → Prop) (locals constants : Values) :
    K → Value → Prop
  | .node _ ty op args, v =>
    match op, args with
    | .number n, [] => v = .num n
    | .boolean b, [] => v = .truth b
    | .ref name, [] => (locals.lookup name <|> constants.lookup name) = some v
    | .call name, actuals =>
      ∃ values, MeansAll calls locals constants actuals values ∧ calls name values v
    | .record name labels, children =>
      match ty with
      | .record _ layout =>
        ∃ values fields, MeansAll calls locals constants children values ∧
          orderedFields layout labels values = some fields ∧ v = .record name fields
      | _ => False
    | .field name, [arg] =>
      ∃ owner fields, Means calls locals constants arg (.record owner fields) ∧
        fields.lookup name = some v
    | .binary symbol, [a, b] =>
      ∃ x, Means calls locals constants a x ∧
        ((symbol = "implies" ∧ x = .truth false ∧ v = .truth true) ∨
          ∃ y, Means calls locals constants b y ∧ Applies symbol ty x y v)
    | .negate, [x] => ∃ b, Means calls locals constants x (.truth b) ∧ v = .truth (!b)
    | .branch, [guard, yes, no] =>
      ∃ b, Means calls locals constants guard (.truth b) ∧
        ((b = true ∧ Means calls locals constants yes v) ∨
          (b = false ∧ Means calls locals constants no v))
    | .bind name, [value, body] =>
      ∃ x, Means calls locals constants value x ∧ Means calls ((name, x) :: locals) constants body v
    | .iterate index state, [count, initial, step] =>
      ∃ n : Int, Means calls locals constants count (.num n) ∧ 0 ≤ n ∧
        ∃ first, Means calls locals constants initial first ∧
          ∀ P : Nat → Value → Prop, P 0 first →
            (∀ i x y, i < n.toNat → P i x →
              Means calls ((index.text, .num (Int.ofNat i)) :: (state.text, x) :: locals)
                constants step y → P (i + 1) y) →
            P n.toNat v
    | .vectorLiteral, [] => v = .vector #[]
    | .vectorLength, [a] =>
      ∃ items, Means calls locals constants a (.vector items) ∧ v = .num (Int.ofNat items.size)
    | .vectorGet, [a, b] =>
      ∃ items i x, Means calls locals constants a (.vector items) ∧
        Means calls locals constants b (.num i) ∧ 0 ≤ i ∧ items[i.toNat]? = some x ∧ v = .num x
    | .vectorPush, [a, b] =>
      ∃ items x, Means calls locals constants a (.vector items) ∧
        Means calls locals constants b (.num x) ∧ v = .vector (items.push x)
    | .success, [x] => ∃ w, Means calls locals constants x w ∧ v = .success w
    | .failure reason, [] => v = .failure reason
    | .cases name errors, subject :: success :: branches =>
      (∃ x, Means calls locals constants subject (.success x) ∧
          Means calls ((name, x) :: locals) constants success v) ∨
        ∃ reason, Means calls locals constants subject (.failure reason) ∧
          MeansBranch calls locals constants reason v errors branches
    | _, _ => True

def MeansAll (calls : String → List Value → Value → Prop) (locals constants : Values) :
    List K → List Value → Prop
  | [], values => values = []
  | e :: rest, values =>
    ∃ x others, Means calls locals constants e x ∧ MeansAll calls locals constants rest others ∧
      values = x :: others

def MeansBranch (calls : String → List Value → Value → Prop) (locals constants : Values)
    (reason : String) (v : Value) : List String → List K → Prop
  | error :: errors, body :: bodies =>
    (reason = error ∧ Means calls locals constants body v) ∨
      MeansBranch calls locals constants reason v errors bodies
  | _, _ => False
end

/-- A call that succeeded, at some depth and fuel. -/
def Calls (rt : Runtime) (name : String) (args : List Value) (v : Value) : Prop :=
  ∃ d depth site s s', rt.program.find? (·.name.text == name) = some d ∧
    (invoke rt depth site d args).run s = .ok (v, s')

private theorem means_branch {calls : String → List Value → Value → Prop}
    {locals constants : Values} {reason : String} {v : Value} {body : K} :
    ∀ (errors : List String) (bodies : List K), (errors.zip bodies).lookup reason = some body →
      Means calls locals constants body v →
      MeansBranch calls locals constants reason v errors bodies := by
  intro errors
  induction errors with
  | nil => intro bodies h; simp at h
  | cons e errors ih =>
    intro bodies h means
    cases bodies with
    | nil => simp at h
    | cons b bodies =>
      simp only [List.zip_cons_cons, List.lookup_cons] at h
      simp only [MeansBranch]
      split at h
      · rename_i same
        cases h
        exact .inl ⟨eq_of_beq same, means⟩
      · exact .inr (ih bodies h means)

private theorem means_all {rt : Runtime} {depth : Nat} {locals : Values} :
    ∀ (es : List K),
      (∀ e ∈ es, ∀ s s' v, (evaluate rt depth locals e).run s = .ok (v, s') →
        Means (Calls rt) locals rt.constants e v) →
      ∀ s s' values, (es.mapM (evaluate rt depth locals)).run s = .ok (values, s') →
        MeansAll (Calls rt) locals rt.constants es values := by
  intro es
  induction es with
  | nil =>
    intro _ s s' values h
    rw [List.mapM_nil] at h
    simp only [MeansAll]
    exact (run_pure_ok h).1.symm
  | cons e es ih =>
    intro each s s' values h
    rw [List.mapM_cons] at h
    obtain ⟨x, _, first, h⟩ := run_bind_ok h
    obtain ⟨others, _, rest, h⟩ := run_bind_ok h
    simp only [MeansAll]
    exact ⟨x, others, each e List.mem_cons_self _ _ _ first,
      ih (fun e member => each e (List.mem_cons_of_mem _ member)) _ _ _ rest,
      (run_pure_ok h).1.symm⟩

/-- Every successful run satisfies what the expression means. -/
theorem evaluate_means {rt : Runtime} {depth : Nat} (e : K) :
    ∀ (locals : Values) (s s' : Nat) (v : Value),
      (evaluate rt depth locals e).run s = .ok (v, s') →
      Means (Calls rt) locals rt.constants e v := by
  intro locals s s' v h
  match e with
  | .node t ty op args =>
    have child : ∀ a ∈ args, ∀ (locals : Values) (s s' : Nat) (v : Value),
        (evaluate rt depth locals a).run s = .ok (v, s') →
        Means (Calls rt) locals rt.constants a v :=
      fun a _ => evaluate_means a
    unfold Means
    split
    · exact eval_number h
    · exact eval_boolean h
    · exact eval_ref h
    · obtain ⟨d, values, below, m, m', n, found, ran, called⟩ := eval_call h
      exact ⟨values, means_all _ (fun a member => child a member locals) _ _ _ ran,
        d, below, t, _, _, found, called⟩
    · obtain ⟨owner, layout, values, fields, _, _, typed, ran, ordered, result⟩ := eval_record h
      subst typed
      exact ⟨values, fields, means_all _ (fun a member => child a member locals) _ _ _ ran,
        ordered, result⟩
    · obtain ⟨owner, fields, _, _, ran, found⟩ := eval_field h
      exact ⟨owner, fields, child _ (by simp) _ _ _ _ ran, found⟩
    · obtain ⟨x, _, _, left, rest⟩ := eval_binary h
      refine ⟨x, child _ (by simp) _ _ _ _ left, ?_⟩
      rcases rest with short | ⟨y, _, _, right, applied⟩
      · exact .inl short
      · exact .inr ⟨y, child _ (by simp) _ _ _ _ right, t, _, _, applied⟩
    · obtain ⟨b, _, _, ran, result⟩ := eval_negate h
      exact ⟨b, child _ (by simp) _ _ _ _ ran, result⟩
    · obtain ⟨b, _, _, _, _, guard, chosen⟩ := eval_branch h
      refine ⟨b, child _ (by simp) _ _ _ _ guard, ?_⟩
      cases b
      · exact .inr ⟨rfl, child _ (by simp) _ _ _ _ chosen⟩
      · exact .inl ⟨rfl, child _ (by simp) _ _ _ _ chosen⟩
    · obtain ⟨x, _, _, _, _, first, then'⟩ := eval_bind h
      exact ⟨x, child _ (by simp) _ _ _ _ first, child _ (by simp) _ _ _ _ then'⟩
    · rename_i index state count initial step
      rw [evaluate.eq_def] at h; dsimp only at h
      obtain ⟨_, _, _, h⟩ := run_bind_ok h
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
      refine ⟨n, child _ (by simp) _ _ _ _ counted, by omega, first,
        child _ (by simp) _ _ _ _ initialised, fun P start turn => ?_⟩
      obtain ⟨out, _, looped, h⟩ := run_bind_ok h
      rw [← (run_pure_ok h).1]
      simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at looped
      have size : ([:n.toNat] : Std.Legacy.Range).size = n.toNat := by
        simp [Std.Legacy.Range.size]
      rw [size] at looped
      have loop : ∀ (count from' : Nat) (x out : Value) (m m' : Nat), from' + count = n.toNat →
          P from' x → (ForIn.forIn (List.range' from' count) x fun i value => do
            visit t
            let value ← evaluate rt depth
              ((index.text, .num (Int.ofNat i)) :: (state.text, value) :: locals) step
            pure (ForInStep.yield value)).run m = .ok (out, m') → P n.toNat out := by
        intro count
        induction count with
        | zero =>
          intro from' x out m m' total holds ran
          rw [List.range'_zero, List.forIn_nil] at ran
          rw [← (run_pure_ok ran).1, ← total, Nat.add_zero]
          exact holds
        | succ count ih =>
          intro from' x out m m' total holds ran
          rw [List.range'_succ, List.forIn_cons] at ran
          obtain ⟨next, _, one, ran⟩ := run_bind_ok ran
          obtain ⟨_, _, _, one⟩ := run_bind_ok one
          obtain ⟨y, _, stepped, one⟩ := run_bind_ok one
          obtain ⟨rfl, _⟩ := run_pure_ok one
          exact ih (from' + 1) y out _ _ (by omega)
            (turn from' x y (by omega) holds (child _ (by simp) _ _ _ _ stepped)) ran
      exact loop n.toNat 0 first out _ _ (Nat.zero_add _) start looped
    · rw [evaluate.eq_def] at h; dsimp only at h
      obtain ⟨_, _, _, h⟩ := run_bind_ok h
      split at h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
        exact (run_throw_ok bad).elim
      · obtain ⟨items, _, looped, h⟩ := run_bind_ok h
        rw [List.forIn_nil] at looped
        rw [← (run_pure_ok h).1, ← (run_pure_ok looped).1]
    · rw [evaluate.eq_def] at h; dsimp only at h
      obtain ⟨_, _, _, h⟩ := run_bind_ok h
      obtain ⟨y, _, ran, h⟩ := run_bind_ok h
      split at h
      · exact ⟨_, child _ (by simp) _ _ _ _ ran, (run_pure_ok h).1.symm⟩
      · exact (run_throw_ok h).elim
    · obtain ⟨items, i, x, _, _, _, _, first, second, nonneg, found, result⟩ := eval_vectorGet h
      exact ⟨items, i, x, child _ (by simp) _ _ _ _ first, child _ (by simp) _ _ _ _ second,
        nonneg, found, result⟩
    · obtain ⟨items, x, _, _, _, _, first, second, _, result⟩ := eval_vectorPush h
      exact ⟨items, x, child _ (by simp) _ _ _ _ first, child _ (by simp) _ _ _ _ second, result⟩
    · obtain ⟨w, _, _, ran, result⟩ := eval_success h
      exact ⟨w, child _ (by simp) _ _ _ _ ran, result⟩
    · exact eval_failure h
    · rcases eval_cases h with ⟨x, _, _, _, _, subject, chosen⟩ |
        ⟨reason, body, _, _, _, _, subject, found, chosen⟩
      · exact .inl ⟨x, child _ (by simp) _ _ _ _ subject, child _ (by simp) _ _ _ _ chosen⟩
      · have member : body ∈ _ := mem_of_lookup_zip found
        exact .inr ⟨reason, child _ (by simp) _ _ _ _ subject,
          means_branch _ _ found
            (child body (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) _ _ _ _ chosen)⟩
    · trivial
termination_by sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp only [Tree.node.sizeOf_spec]
  omega

end Pendula.Front
