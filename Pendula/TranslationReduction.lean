import Pendula.Equality
import Pendula.TranslationFuel
import Pendula.TranslationSites

/-!
`Faithful` gives `Translation` (issue #170). What is left to prove of the translation is
`Faithful`: nothing else stands between a strict model and a strict function.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

local elab "model_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Model (`Pendula.Proof ++ n.getId))

local elab "logic_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Logic (`Pendula.Proof ++ n.getId))

local elab "logic_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Logic (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- A function whose model was not built is not strict: the refused model returns two
different values on one of its assignments. -/
private theorem refused_not_strict : ¬ Model.refused.Strict := by
  intro strict
  have one := strict.2.2.2 [1] (by decide)
  revert one
  decide

private theorem same_number (v : Assignment) (a b : Number)
    (h : (a.same b).eval v = true) : a.value v = b.value v := by
  change ((a.le b).eval v && (b.le a).eval v) = true at h
  rw [Number.eval_le, Number.eval_le, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

private theorem same_entry (v : Assignment) (a b : SymbolicEntry) (h : (a.same b).eval v = true) :
    (⟨a.key.value v, a.quantite.value v, a.titulaire.value v⟩ : TableEntry) =
      ⟨b.key.value v, b.quantite.value v, b.titulaire.value v⟩ := by
  change ((a.key.same b.key).eval v &&
    ((a.quantite.same b.quantite).eval v && (a.titulaire.same b.titulaire).eval v)) = true at h
  simp only [Bool.and_eq_true] at h
  rw [same_number v _ _ h.1, same_number v _ _ h.2.1, same_number v _ _ h.2.2]

private theorem constant_eval (a : Lin) (v : Assignment) (h : a.coeff.isEmpty = true) :
    a.eval v = a.bias := by
  have none : a.coeff = [] := List.isEmpty_iff.mp h
  change a.bias + (logic_private% Lin.dot) a.coeff v = a.bias
  rw [none, logic_unfolded% Lin.dot]
  rfl

private theorem same_entries (v : Assignment) (a b : SymbolicTable) (h : (a.same b).eval v = true) :
    tableEntries a v = tableEntries b v := by
  have equal : ∀ f : Formula, (Formula.both
      (.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)) f).eval v = true →
      a.length.eval v = b.length.eval v ∧ f.eval v = true := by
    intro f h
    simp only [Formula.eval, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, h.2⟩
  -- Equal lengths, and equal entries as far as the length goes.
  have enough : a.length.eval v = b.length.eval v →
      (0 < a.length.eval v → (a.first.same b.first).eval v = true) →
      (1 < a.length.eval v → (a.second.same b.second).eval v = true) →
      tableEntries a v = tableEntries b v := by
    intro lengths first second
    unfold tableEntries
    rw [← lengths]
    match n : a.length.eval v with
    | 0 => rfl
    | 1 =>
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
      rw [same_entry v _ _ (first (by omega))]
    | k + 2 =>
      simp only [List.take_succ_cons, List.take_nil, List.map_cons, List.map_nil]
      rw [same_entry v _ _ (first (by omega)), same_entry v _ _ (second (by omega))]
  unfold SymbolicTable.same at h
  dsimp only at h
  split at h
  all_goals rename_i known
  · simp only [Formula.eval, Bool.and_eq_true, decide_eq_true_eq] at h
    have lengths : a.length.eval v = b.length.eval v := by omega
    have zero : a.length.eval v = 0 := by
      split at known
      · rename_i constant; rw [constant_eval _ v constant]; exact Option.some.inj known
      · split at known
        · rename_i constant
          rw [lengths, constant_eval _ v constant]; exact Option.some.inj known
        · cases known
    exact enough lengths (by omega) (by omega)
  · obtain ⟨lengths, first⟩ := equal _ h
    have one : a.length.eval v = 1 := by
      split at known
      · rename_i constant; rw [constant_eval _ v constant]; exact Option.some.inj known
      · split at known
        · rename_i constant
          rw [lengths, constant_eval _ v constant]; exact Option.some.inj known
        · cases known
    exact enough lengths (fun _ => first) (by omega)
  · obtain ⟨lengths, both⟩ := equal _ h
    simp only [Formula.eval, Bool.and_eq_true] at both
    exact enough lengths (fun _ => both.1) (fun _ => both.2)
  · obtain ⟨lengths, either⟩ := equal _ h
    simp only [Formula.eval, SymbolicTable.active, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at either
    have active : ∀ i, (Lin.const (i + 1)).eval v = i + 1 := fun _ => rfl
    simp only [active] at either
    refine enough lengths (fun some => ?_) (fun two => ?_)
    · rcases either with none | ⟨first, _⟩
      · omega
      · exact first
    · rcases either with none | ⟨_, short | second⟩
      · omega
      · omega
      · exact second

mutual
/-- What `Sym.same` accepts on `v` stands for one value. -/
private theorem same_value_of (v : Assignment) : (x : Sym) → ∀ (ty : Ty) (y : Sym) (a b : Value),
    Denotes v ty x a → Denotes v ty y b → (x.same y).eval v = true → a = b
  | .num n, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    rename_i m k k'
    exact congrArg Value.num (one.trans ((same_number v n m h).trans two.symm))
  | .flag f, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    rename_i g k k'
    change ((f.eval v && g.eval v) || (!f.eval v && !g.eval v)) = true at h
    refine congrArg Value.truth (one.trans (Eq.trans ?_ two.symm))
    revert h
    cases f.eval v <;> cases g.eval v <;> simp
  | .record name xs, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    rename_i other ys
    change (if name = other then (model_private% sameFields) xs ys else .lit false).eval v = true at h
    split at h
    case isFalse => exact absurd h Bool.false_ne_true
    rename_i names
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    obtain ⟨rfl, one⟩ := one
    obtain ⟨rfl, two⟩ := two
    cases ty <;> try exact one.elim
    rw [names, same_fields v xs _ _ _ _ one two h]
  | .table name t, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    rename_i other u
    change (if name = other then t.same u else .lit false).eval v = true at h
    split at h
    case isFalse => exact absurd h Bool.false_ne_true
    rename_i names
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    rw [← one.1, ← two.1, one.2, two.2, names, same_entries v _ _ h]
  | .success x, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    cases ty <;> try exact one.elim
    rw [same_value_of v x _ _ _ _ one two h]
  | .failure i, ty, y, a, b, one, two, h => by
    cases y <;> try exact absurd h Bool.false_ne_true
    cases a <;> unfold Denotes at one <;> try exact False.elim one
    cases b <;> unfold Denotes at two <;> try exact False.elim two
    cases ty <;> try exact one.elim
    have tags := beq_iff_eq.mp h
    subst tags
    rw [Option.some.inj (one.symm.trans two)]

private theorem same_fields (v : Assignment) : (xs : List (String × Sym)) →
    ∀ (fields : List (String × Ty)) (ys : List (String × Sym)) (a b : Values),
    DenotesFields v fields xs a → DenotesFields v fields ys b →
    ((model_private% sameFields) xs ys).eval v = true → a = b
  | [], fields, ys, a, b, one, two, h => by
    cases ys <;> try exact absurd h Bool.false_ne_true
    cases a <;> unfold DenotesFields at one <;> try exact False.elim one
    cases b <;> unfold DenotesFields at two <;> try exact False.elim two
    rfl
  | (k, x) :: xs, fields, ys, a, b, one, two, h => by
    cases ys <;> try exact absurd h Bool.false_ne_true
    rename_i g ys
    obtain ⟨l, y⟩ := g
    change (if k = l then Formula.both (x.same y) ((model_private% sameFields) xs ys)
      else .lit false).eval v = true at h
    split at h
    case isFalse => exact absurd h Bool.false_ne_true
    rename_i keys
    cases a <;> unfold DenotesFields at one <;> try exact False.elim one
    cases b <;> unfold DenotesFields at two <;> try exact False.elim two
    rename_i p as q bs
    obtain ⟨label, value⟩ := p
    obtain ⟨label', value'⟩ := q
    cases fields <;> try exact one.elim
    obtain ⟨rfl, one, ones⟩ := one
    obtain ⟨rfl, two, twos⟩ := two
    simp only [Formula.eval, Bool.and_eq_true] at h
    have first : value = value' := same_value_of v x _ _ _ _ one two h.1
    rw [keys, first, same_fields v xs _ _ _ _ ones twos h.2]
end

/-- Every obligation has a value of its return type. -/
private theorem output_inhabited (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) : ∀ o ∈ tasks,
      ∃ a, (evaluator_private% valueMatches) o.decl.output a = true := by
  intro o member
  have plain := (plain_obligations f tasks h o member).2
  cases output : o.decl.output with
  | outcome payload reasons =>
    rw [output] at plain
    refine ⟨.success (dflt payload), ?_⟩
    rw [matches_eq]
    exact dflt_matches plain
  | _ =>
    rw [output] at plain
    exact ⟨_, dflt_matches plain⟩

theorem translation_of_faithful (faithful : Faithful) : Translation := by
  have fuelPre := fun unit d args => readPre_settled unit d args
  have fuelPost := fun unit d args r => readPost_settled unit d args r
  have fuelBody := fun unit d args => invoke_settled unit d args
  intro f tasks listed o member strict
  have built : o.notBuilt = false := by
    cases h : o.notBuilt with
    | false => rfl
    | true =>
      rw [refused_of_notBuilt f tasks listed o member h] at strict
      exact (refused_not_strict strict).elim
  obtain ⟨agrees, covers, backed⟩ := faithful f tasks listed o member built
  obtain ⟨inhabited, correct, defined, unique⟩ := strict
  obtain ⟨z, zTyped⟩ := output_inhabited f tasks listed o member
  have okEnded : ∀ {α : Type} (x : α), Ended (.ok x : Except Issue α) := fun _ _ h => by cases h
  have errEnded : ∀ {α : Type} (e : Issue), e.tag ≠ "EVAL_LIMIT" → Ended (.error e : Except Issue α) :=
    fun e h e' s => by cases s; exact h
  -- The assignment of an input, and that it is accepted when the input is admitted.
  have accepted : ∀ args v w, Admitted f.unit o.decl args → inputs o.decl v = .ok w →
      w.inputs.map (·.2) = args → (o.model.entry.run v).accepted = true := by
    intro args v w ⟨_, fuel, left, ran⟩ read same
    have h := (agrees v w read).entry
    rw [same] at h
    cases run : o.model.entry.run v with
    | returned _ => rfl
    | outside =>
      rw [run] at h; obtain ⟨g, e, r, t⟩ := h
      have := fuelPre f.unit o.decl args fuel g (by rw [ran]; exact okEnded _)
        (by rw [r]; exact errEnded e (by rw [t]; decide))
      rw [ran, r] at this; cases this
    | fault _ =>
      rw [run] at h; obtain ⟨g, e, r, _, t⟩ := h
      have := fuelPre f.unit o.decl args fuel g (by rw [ran]; exact okEnded _)
        (by rw [r]; exact errEnded e t)
      rw [ran, r] at this; cases this
  -- What the entry says of every typed input.
  have entry : ∀ args, WellTyped o.decl args →
      (∃ fuel left, readPre f.unit o.decl args fuel = .ok ((), left)) ∨
      (∃ fuel e, readPre f.unit o.decl args fuel = .error e ∧ e.tag = "PRECONDITION") := by
    intro args typed
    obtain ⟨v, w, read, rfl, _⟩ := covers args z z typed zTyped zTyped
    have h := (agrees v w read).entry
    have nofault := (correct v).1
    cases run : o.model.entry.run v with
    | returned _ => rw [run] at h; exact .inl h
    | outside => rw [run] at h; exact .inr h
    | fault _ => rw [run] at nofault; cases nofault
  have body : ∀ args, Admitted f.unit o.decl args → ∃ fuel result left,
      (invoke (runtime f.unit) fuel o.decl.name o.decl args).run fuel = .ok (result, left) ∧
        (evaluator_private% valueMatches) o.decl.output result = true := by
    intro args ok
    obtain ⟨v, w, read, rfl, _⟩ := covers args z z ok.1 zTyped zTyped
    have yes := accepted _ v w ok read rfl
    have h := (agrees v w read).body yes
    obtain ⟨out, ran⟩ := (correct v).2 yes
    rw [ran] at h
    obtain ⟨fuel, result, left, r, _, t⟩ := h
    exact ⟨fuel, result, left, r, t⟩
  have post : ∀ args r, Admitted f.unit o.decl args →
      (evaluator_private% valueMatches) o.decl.output r = true →
      (∃ fuel left, readPost f.unit o.decl args r fuel = .ok ((), left)) ∨
      (∃ fuel e, readPost f.unit o.decl args r fuel = .error e ∧ e.tag = "POSTCONDITION") := by
    intro args r ok typed
    obtain ⟨v, w, read, rfl, c, _, p, _⟩ := covers args r z ok.1 typed zTyped
    have yes := accepted _ v w ok read rfl
    have h := (agrees v w read).left yes r c p
    have nofault := defined v yes
    cases run : o.model.left.run v with
    | returned _ => rw [run] at h; exact .inl h.1
    | outside => rw [run] at h; exact .inr h
    | fault _ => rw [run] at nofault; cases nofault
  have byEnd : ∀ {α : Type} {e : Issue} {P : Prop}, (e.tag ≠ "EVAL_LIMIT" → P) →
      P ∨ e.tag = "EVAL_LIMIT" := fun {_ e _} h => by
    by_cases t : e.tag = "EVAL_LIMIT"
    · exact .inr t
    · exact .inl (h t)
  constructor
  case inhabited =>
    obtain ⟨v, yes⟩ := inhabited
    obtain ⟨v', w, read, yes⟩ := backed v yes
    have a := agrees v' w read
    refine ⟨_, a.typed, ?_⟩
    have h := a.entry
    cases run : o.model.entry.run v' with
    | returned _ => rw [run] at h; exact h
    | outside => rw [run] at yes; cases yes
    | fault _ => rw [run] at yes; cases yes
  case checked =>
    intro args typed
    rcases entry args typed with ⟨fuel, left, r⟩ | ⟨fuel, e, r, t⟩
    · exact ⟨fuel, fun e h => by rw [r] at h; cases h⟩
    · exact ⟨fuel, fun e' h => by rw [r] at h; cases h; rw [t]; decide⟩
  case returns =>
    intro args ok
    obtain ⟨fuel, result, left, r, _⟩ := body args ok
    exact ⟨fuel, result, left, r⟩
  case readable =>
    intro args r ok typed
    rcases post args r ok typed with ⟨fuel, left, r⟩ | ⟨fuel, e, r, t⟩
    · exact ⟨fuel, fun e h => by rw [r] at h; cases h⟩
    · exact ⟨fuel, fun e' h => by rw [r] at h; cases h; rw [t]; decide⟩
  case decided =>
    intro args fuel e typed r
    refine byEnd (α := Unit) fun t => ?_
    rcases entry args typed with ⟨g, left, q⟩ | ⟨g, e', q, t'⟩
    · have := fuelPre f.unit o.decl args fuel g (by rw [r]; exact errEnded e t)
        (by rw [q]; exact okEnded _)
      rw [r, q] at this; cases this
    · have := fuelPre f.unit o.decl args fuel g (by rw [r]; exact errEnded e t)
        (by rw [q]; exact errEnded e' (by rw [t']; decide))
      rw [r, q] at this; cases this; exact t'
  case correct =>
    intro args fuel ok
    obtain ⟨g, result, left, q, typed⟩ := body args ok
    cases r : (invoke (runtime f.unit) fuel o.decl.name o.decl args).run fuel with
    | ok p =>
      have := fuelBody f.unit o.decl args fuel g (by dsimp only; rw [r]; exact okEnded _)
        (by dsimp only; rw [q]; exact okEnded _)
      dsimp only at this
      rw [r, q] at this
      obtain ⟨x, l⟩ := p
      cases this; exact typed
    | error e =>
      change e.tag = "EVAL_LIMIT"
      by_cases t : e.tag = "EVAL_LIMIT"
      · exact t
      · have := fuelBody f.unit o.decl args fuel g (by dsimp only; rw [r]; exact errEnded e t)
          (by dsimp only; rw [q]; exact okEnded _)
        dsimp only at this
        rw [r, q] at this; cases this
  case defined =>
    intro args result fuel e ok typed r
    refine byEnd (α := Unit) fun t => ?_
    rcases post args result ok typed with ⟨g, left, q⟩ | ⟨g, e', q, t'⟩
    · have := fuelPost f.unit o.decl args result fuel g (by rw [r]; exact errEnded e t)
        (by rw [q]; exact okEnded _)
      rw [r, q] at this; cases this
    · have := fuelPost f.unit o.decl args result fuel g (by rw [r]; exact errEnded e t)
        (by rw [q]; exact errEnded e' (by rw [t']; decide))
      rw [r, q] at this; cases this; exact t'
  case unique =>
    intro args a b ok ⟨aTyped, fa, la, ra⟩ ⟨bTyped, fb, lb, rb⟩
    obtain ⟨v, w, read, rfl, ca, cb, pa, pb⟩ := covers args a b ok.1 aTyped bTyped
    have yes := accepted _ v w ok read rfl
    have l := (agrees v w read).left yes a ca pa
    have r := (agrees v w read).right yes b cb pb
    have one := unique v yes
    have returned : ∀ c flow g k, readPost f.unit o.decl (w.inputs.map (·.2)) c g = .ok ((), k) →
        PostAgrees f.unit o.decl (w.inputs.map (·.2)) v c flow →
        ∃ x, flow = .returned x ∧ Denotes v o.decl.output x c := by
      intro c flow g k ran h
      cases flow with
      | returned x => exact ⟨x, rfl, h.2⟩
      | outside =>
        obtain ⟨g', e, q, t⟩ := h
        have := fuelPost f.unit o.decl _ c g g' (by rw [ran]; exact okEnded _)
          (by rw [q]; exact errEnded e (by rw [t]; decide))
        rw [ran, q] at this; cases this
      | fault _ =>
        obtain ⟨g', e, q, _, t⟩ := h
        have := fuelPost f.unit o.decl _ c g g' (by rw [ran]; exact okEnded _)
          (by rw [q]; exact errEnded e t)
        rw [ran, q] at this; cases this
    obtain ⟨x, ex, dx⟩ := returned a _ fa la ra l
    obtain ⟨y, ey, dy⟩ := returned b _ fb lb rb r
    rw [ex, ey] at one
    change (!(x.same y).eval v) = false at one
    rw [same_value_of v x _ y a b dx dy (by simpa using one)]
    exact beq_self_eq_true b

end Pendula.Proof
