import Pendula.PilotRun
import Lean.Elab.Term
import Lean.Meta.Reduce

/-!
What a successful run of a function of the pilot means, as a relation that `simp`
can unfold.

`Run rt locals e v` reads the tree `e` once: for each node it says what a success
implies about its children. `run_of_evaluate` proves it from the lemmas of
`PilotRun.lean`. Applied to the body of a concrete function of `pilotUnit`,
`simp only [Run, ...]` then gives its meaning without naming any token or type of
the tree.
-/

set_option autoImplicit false

namespace Pendula.Front

/-- Some run of the call succeeded with `v`, whatever the fuel and depth. -/
def Call (rt : Runtime) (d : Decl Ty) (args : List Value) (v : Value) : Prop :=
  ∃ depth site s s', (invoke rt depth site d args).run s = .ok (v, s')

/-- A call by name, as a `call` node makes it. -/
def Fn (rt : Runtime) (name : String) (args : List Value) (v : Value) : Prop :=
  ∃ d, rt.program.find? (·.name.text == name) = some d ∧ Call rt d args v

/-- What a successful binary operation of the pilot says about its result. `=` and
`!=` are only read on numbers, the only values the bodies of the pilot compare. -/
def Bin (symbol : String) (a b v : Value) : Prop :=
  if symbol = "and" then ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (x && y)
  else if symbol = "or" then ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (x || y)
  else if symbol = "implies" then ∃ x y, a = .truth x ∧ b = .truth y ∧ v = .truth (!x || y)
  else if symbol = "<" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x < y))
  else if symbol = "<=" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x ≤ y))
  else if symbol = ">" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x > y))
  else if symbol = ">=" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .truth (decide (x ≥ y))
  else if symbol = "+" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .num (x + y)
  else if symbol = "-" then ∃ x y, a = .num x ∧ b = .num y ∧ v = .num (x - y)
  else if symbol = "=" then ∀ x y, a = .num x → b = .num y → v = .truth (decide (x = y))
  else if symbol = "!=" then ∀ x y, a = .num x → b = .num y → v = .truth (!decide (x = y))
  else True

theorem bin_of_binary {t : Token} {ty : Ty} {symbol : String} {a b v : Value} {s s' : Nat}
    (h : (binary t ty symbol a b).run s = .ok (v, s')) : Bin symbol a b v := by
  unfold Bin
  refine dite (symbol = "and") (fun is => ?_) (fun no0 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_and h
  rw [ite_eq_right no0]
  refine dite (symbol = "or") (fun is => ?_) (fun no1 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_or h
  rw [ite_eq_right no1]
  refine dite (symbol = "implies") (fun is => ?_) (fun no2 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_implies h
  rw [ite_eq_right no2]
  refine dite (symbol = "<") (fun is => ?_) (fun no3 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_lt h
  rw [ite_eq_right no3]
  refine dite (symbol = "<=") (fun is => ?_) (fun no4 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_le h
  rw [ite_eq_right no4]
  refine dite (symbol = ">") (fun is => ?_) (fun no5 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_gt h
  rw [ite_eq_right no5]
  refine dite (symbol = ">=") (fun is => ?_) (fun no6 => ?_)
  · rw [ite_eq_left is]
    subst is
    exact binary_ge h
  rw [ite_eq_right no6]
  refine dite (symbol = "+") (fun is => ?_) (fun no7 => ?_)
  · rw [ite_eq_left is]
    subst is
    obtain ⟨x, y, ha, hb, hv, _⟩ := binary_add h
    exact ⟨x, y, ha, hb, hv⟩
  rw [ite_eq_right no7]
  refine dite (symbol = "-") (fun is => ?_) (fun no8 => ?_)
  · rw [ite_eq_left is]
    subst is
    obtain ⟨x, y, ha, hb, hv, _⟩ := binary_sub h
    exact ⟨x, y, ha, hb, hv⟩
  rw [ite_eq_right no8]
  refine dite (symbol = "=") (fun is => ?_) (fun no9 => ?_)
  · rw [ite_eq_left is]
    subst is
    rintro x y rfl rfl
    rw [binary_equal (by rfl) h]
    show Value.truth (Value.beq (.num x) (.num y)) = _
    rw [Value.beq]
    congr 1
  rw [ite_eq_right no9]
  refine dite (symbol = "!=") (fun is => ?_) (fun no10 => ?_)
  · rw [ite_eq_left is]
    subst is
    rintro x y rfl rfl
    rw [binary_differ (by rfl) h]
    show Value.truth (!(Value.beq (.num x) (.num y))) = _
    rw [Value.beq]
    congr 1
  rw [ite_eq_right no10]
  trivial

/-- `k` turns of a loop from `x`, the turns being numbered from zero. -/
def Iter (turn : Nat → Value → Value → Prop) : Nat → Value → Value → Prop
  | 0, x, out => x = out
  | k + 1, x, out => ∃ mid, Iter turn k x mid ∧ turn k mid out

mutual
def Run (rt : Runtime) : K → Values → Value → Prop
  | .node _ _ (.number n) [], _, v => v = .num n
  | .node _ _ (.boolean b) [], _, v => v = .truth b
  | .node _ _ (.ref name) [], l, v => (l.lookup name <|> rt.constants.lookup name) = some v
  | .node _ _ (.call name) actuals, l, v => ∃ args, RunList rt actuals l args ∧ Fn rt name args v
  | .node _ ty (.record name labels) children, l, v =>
    ∃ owner layout values fields, ty = .record owner layout ∧ RunList rt children l values ∧
      orderedFields layout labels values = some fields ∧ v = .record name fields
  | .node _ _ (.field name) [a], l, v =>
    ∃ owner fields, Run rt a l (.record owner fields) ∧ fields.lookup name = some v
  | .node _ _ (.binary symbol) [a, b], l, v =>
    ∃ x, Run rt a l x ∧ ((symbol = "implies" ∧ x = .truth false ∧ v = .truth true) ∨
      ∃ y, Run rt b l y ∧ Bin symbol x y v)
  | .node _ _ .negate [a], l, v => ∃ b, Run rt a l (.truth b) ∧ v = .truth (!b)
  | .node _ _ .widen [a], l, v => Run rt a l v
  | .node _ _ .branch [c, y, n], l, v =>
    (Run rt c l (.truth true) ∧ Run rt y l v) ∨ (Run rt c l (.truth false) ∧ Run rt n l v)
  | .node _ _ (.bind name) [a, body], l, v => ∃ x, Run rt a l x ∧ Run rt body ((name, x) :: l) v
  | .node _ _ (.iterate index state) [count, initial, step], l, v =>
    ∃ n : Int, 0 ≤ n ∧ Run rt count l (.num n) ∧ ∃ x, Run rt initial l x ∧
      Iter (fun i x y => Run rt step ((index.text, .num (Int.ofNat i)) :: (state.text, x) :: l) y)
        n.toNat x v
  | .node _ _ .vectorLiteral args, l, v =>
    ∃ values : List Int, v = .vector values.toArray ∧ RunList rt args l (values.map Value.num)
  | .node _ _ .vectorLength [a], l, v =>
    ∃ items, Run rt a l (.vector items) ∧ v = .num (Int.ofNat items.size)
  | .node _ _ .vectorGet [a, b], l, v =>
    ∃ items i x, Run rt a l (.vector items) ∧ Run rt b l (.num i) ∧ 0 ≤ i ∧
      items[i.toNat]? = some x ∧ v = .num x
  | .node _ _ .vectorPush [a, b], l, v =>
    ∃ items x, Run rt a l (.vector items) ∧ Run rt b l (.num x) ∧ v = .vector (items.push x)
  | .node _ _ .success [a], l, v => ∃ w, Run rt a l w ∧ v = .success w
  | .node _ _ (.failure reason) [], _, v => v = .failure reason
  | .node _ _ (.cases name errors) (subject :: success :: branches), l, v =>
    (∃ x, Run rt subject l (.success x) ∧ Run rt success ((name, x) :: l) v) ∨
      (∃ reason, Run rt subject l (.failure reason) ∧ RunBranch rt errors branches reason l v)
  | _, _, _ => True

def RunList (rt : Runtime) : List K → Values → List Value → Prop
  | [], _, out => out = []
  | a :: rest, l, out => ∃ x xs, Run rt a l x ∧ RunList rt rest l xs ∧ out = x :: xs

def RunBranch (rt : Runtime) : List String → List K → String → Values → Value → Prop
  | e :: errors, b :: branches, reason, l, v =>
    (reason = e ∧ Run rt b l v) ∨ (reason ≠ e ∧ RunBranch rt errors branches reason l v)
  | _, _, _, _, _ => False
end

theorem runList_of_mapM {rt : Runtime} {depth : Nat} {l : Values} :
    ∀ (es : List K),
      (∀ e ∈ es, ∀ s s' v, (evaluate rt depth l e).run s = .ok (v, s') → Run rt e l v) →
      ∀ s s' values, (es.mapM (evaluate rt depth l)).run s = .ok (values, s') →
        RunList rt es l values := by
  intro es
  induction es with
  | nil =>
    intro _ s s' values h
    rw [List.mapM_nil] at h
    rw [RunList]
    exact (run_pure_ok h).1.symm
  | cons a rest ih =>
    intro each s s' values h
    rw [List.mapM_cons] at h
    obtain ⟨x, _, first, h⟩ := run_bind_ok h
    obtain ⟨xs, _, others, h⟩ := run_bind_ok h
    rw [RunList]
    exact ⟨x, xs, each a (by simp) _ _ _ first,
      ih (fun e member => each e (by simp [member])) _ _ _ others, (run_pure_ok h).1.symm⟩

theorem runBranch_of_lookup {rt : Runtime} {l : Values} {v : Value} {reason : String} :
    ∀ (errors : List String) (branches : List K) (body : K),
      (errors.zip branches).lookup reason = some body → Run rt body l v →
      RunBranch rt errors branches reason l v := by
  intro errors
  induction errors with
  | nil => simp
  | cons e errors ih =>
    intro branches body found holds
    cases branches with
    | nil => simp at found
    | cons b branches =>
      rw [List.zip_cons_cons, List.lookup_cons] at found
      rw [RunBranch]
      split at found
      · rename_i same
        cases found
        exact .inl ⟨eq_of_beq same, holds⟩
      · rename_i other
        exact .inr ⟨by simpa using other, ih _ _ found holds⟩

theorem iterate_of_evaluate {rt : Runtime} {depth s s' : Nat} {locals : Values} {t : Token}
    {ty : Ty} {v : Value} {index state : Token} {count initial step : K}
    (counts : ∀ (depth : Nat) (l : Values) (s s' : Nat) (v : Value),
      (evaluate rt depth l count).run s = .ok (v, s') → Run rt count l v)
    (initials : ∀ (depth : Nat) (l : Values) (s s' : Nat) (v : Value),
      (evaluate rt depth l initial).run s = .ok (v, s') → Run rt initial l v)
    (steps : ∀ (depth : Nat) (l : Values) (s s' : Nat) (v : Value),
      (evaluate rt depth l step).run s = .ok (v, s') → Run rt step l v)
    (h : (evaluate rt depth locals
      (.node t ty (.iterate index state) [count, initial, step])).run s = .ok (v, s')) :
    ∃ n : Int, 0 ≤ n ∧ Run rt count locals (.num n) ∧ ∃ x, Run rt initial locals x ∧
      Iter (fun i x y => Run rt step ((index.text, .num (Int.ofNat i)) :: (state.text, x) :: locals) y)
        n.toNat x v := by
  obtain ⟨n, nonneg, ⟨_, _, counted⟩, done⟩ := eval_iterate
    (fun _ i out => ∃ x, Run rt initial locals x ∧
      Iter (fun i x y => Run rt step ((index.text, .num (Int.ofNat i)) :: (state.text, x) :: locals) y)
        i x out) h
    (fun _ x _ _ _ _ _ ran => ⟨x, initials _ _ _ _ _ ran, rfl⟩)
    (fun _ _ x _ _ _ _ holds ran => by
      obtain ⟨x0, start, turns⟩ := holds
      exact ⟨x0, start, x, turns, steps _ _ _ _ _ ran⟩)
  exact ⟨n, nonneg, counts _ _ _ _ _ counted, done⟩

theorem run_of_evaluate {rt : Runtime} (e : K) :
    ∀ (depth : Nat) (l : Values) (s s' : Nat) (v : Value),
      (evaluate rt depth l e).run s = .ok (v, s') → Run rt e l v := by
  match e with
  | .node t ty op children =>
    have ih : ∀ c ∈ children, ∀ (depth : Nat) (l : Values) (s s' : Nat) (v : Value),
        (evaluate rt depth l c).run s = .ok (v, s') → Run rt c l v :=
      fun c _ => run_of_evaluate c
    intro depth l s s' v h
    unfold Run
    split
    all_goals try exact True.intro
    all_goals rename_i heq
    all_goals cases heq
    · exact eval_number h
    · exact eval_boolean h
    · exact eval_ref h
    · obtain ⟨d, values, _, _, _, _, found, args, called⟩ := eval_call h
      exact ⟨values, runList_of_mapM _ (fun c m => ih c m _ _) _ _ _ args,
        d, found, _, _, _, _, called⟩
    · obtain ⟨owner, layout, values, fields, _, _, isRecord, args, ordered, result⟩ := eval_record h
      exact ⟨owner, layout, values, fields, isRecord,
        runList_of_mapM _ (fun c m => ih c m _ _) _ _ _ args, ordered, result⟩
    · obtain ⟨owner, fields, _, _, ran, found⟩ := eval_field h
      exact ⟨owner, fields, ih _ (by simp) _ _ _ _ _ ran, found⟩
    · obtain ⟨x, _, _, left, rest⟩ := eval_binary h
      refine ⟨x, ih _ (by simp) _ _ _ _ _ left, ?_⟩
      rcases rest with short | ⟨y, _, _, right, applied⟩
      · exact .inl short
      · exact .inr ⟨y, ih _ (by simp) _ _ _ _ _ right, bin_of_binary applied⟩
    · obtain ⟨b, _, _, ran, result⟩ := eval_negate h
      exact ⟨b, ih _ (by simp) _ _ _ _ _ ran, result⟩
    · obtain ⟨_, _, ran⟩ := eval_widen h
      exact ih _ (by simp) _ _ _ _ _ ran
    · obtain ⟨b, _, _, _, _, guard, chosen⟩ := eval_branch h
      cases b
      · exact .inr ⟨ih _ (by simp) _ _ _ _ _ guard, ih _ (by simp) _ _ _ _ _ chosen⟩
      · exact .inl ⟨ih _ (by simp) _ _ _ _ _ guard, ih _ (by simp) _ _ _ _ _ chosen⟩
    · obtain ⟨x, _, _, _, _, ran, body⟩ := eval_bind h
      exact ⟨x, ih _ (by simp) _ _ _ _ _ ran, ih _ (by simp) _ _ _ _ _ body⟩
    · exact iterate_of_evaluate (ih _ (by simp)) (ih _ (by simp)) (ih _ (by simp)) h
    · obtain ⟨values, _, result, _, _, ran⟩ := eval_vectorLiteral h
      exact ⟨values, result, runList_of_mapM _ (fun c m => ih c m _ _) _ _ _ ran⟩
    · obtain ⟨items, _, _, ran, result⟩ := eval_vectorLength h
      exact ⟨items, ih _ (by simp) _ _ _ _ _ ran, result⟩
    · obtain ⟨items, i, x, _, _, _, _, ran, ran', nonneg, found, result⟩ := eval_vectorGet h
      exact ⟨items, i, x, ih _ (by simp) _ _ _ _ _ ran, ih _ (by simp) _ _ _ _ _ ran',
        nonneg, found, result⟩
    · obtain ⟨items, x, _, _, _, _, ran, ran', _, result⟩ := eval_vectorPush h
      exact ⟨items, x, ih _ (by simp) _ _ _ _ _ ran, ih _ (by simp) _ _ _ _ _ ran', result⟩
    · obtain ⟨w, _, _, ran, result⟩ := eval_success h
      exact ⟨w, ih _ (by simp) _ _ _ _ _ ran, result⟩
    · exact eval_failure h
    · rcases eval_cases h with ⟨x, _, _, _, _, ran, body⟩ | ⟨reason, chosen, _, _, _, _, ran, found, body⟩
      · exact .inl ⟨x, ih _ (by simp) _ _ _ _ _ ran, ih _ (by simp) _ _ _ _ _ body⟩
      · refine .inr ⟨reason, ih _ (by simp) _ _ _ _ _ ran,
          runBranch_of_lookup _ _ _ found (ih _ ?_ _ _ _ _ _ body)⟩
        have := mem_of_lookup_zip found
        simp [this]
termination_by sizeOf e

/-- A successful call ran the body with the parameters bound to the arguments. -/
theorem Call.body {rt : Runtime} {d : Decl Ty} {args : List Value} {v : Value}
    (h : Call rt d args v) : Run rt d.body ((d.params.map (·.1.text)).zip args) v := by
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨_, ⟨_, _, body⟩, _⟩ := invoke_ok h
  exact run_of_evaluate _ _ _ _ _ _ body

/-- A property of a loop that holds at the start and that each turn keeps. -/
theorem Iter.invariant {turn : Nat → Value → Value → Prop} {P : Nat → Value → Prop} {x out : Value}
    {count : Nat} (h : Iter turn count x out) (start : P 0 x)
    (keep : ∀ i a b, i < count → P i a → turn i a b → P (i + 1) b) : P count out := by
  induction count generalizing out with
  | zero => cases h; exact start
  | succ k ih =>
    obtain ⟨mid, before, last⟩ := h
    exact keep _ _ _ (Nat.lt_succ_self k)
      (ih before fun i a b less => keep i a b (Nat.lt_succ_of_lt less)) last

/-- `p` of the function that was found. -/
def OnDecl (p : Decl Ty → Prop) : Option (Decl Ty) → Prop
  | some d => p d
  | none => False

/-- A call by name ran the body of the function of that name. -/
theorem Fn.body {rt : Runtime} {name : String} {args : List Value} {v : Value}
    (h : Fn rt name args v) (found : Option (Decl Ty))
    (eq : rt.program.find? (·.name.text == name) = found) :
    OnDecl (fun d => Run rt d.body ((d.params.map (·.1.text)).zip args) v) found := by
  obtain ⟨d, has, call⟩ := h
  rw [← eq, has]
  exact call.body

open Lean Elab Term Meta in
/-- The term, fully reduced: used to read a function out of `pilotUnit`. -/
elab "reduced% " e:term : term => do
  let value ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  withTransparency .all <|
    Meta.reduce (← instantiateMVars value) (explicitOnly := false) (skipTypes := false)

end Pendula.Front
