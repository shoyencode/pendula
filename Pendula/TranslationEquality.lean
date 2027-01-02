import Pendula.TranslationSim

/-!
Equality in the induction (`Simulates`): the formula `Sym.same` holds exactly when the two
values are equal, and the evaluator finds the same answer, whatever it costs.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "model_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Model (`Pendula.Proof ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

/-! ### The formula -/

private theorem same_number (v : Assignment) (a b : Number) :
    (a.same b).eval v = true ↔ a.value v = b.value v := by
  change ((a.le b).eval v && (b.le a).eval v) = true ↔ _
  simp only [Number.eval_le, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem same_flag (v : Assignment) (f g : Formula) :
    ((Sym.flag f).same (.flag g)).eval v = true ↔ f.eval v = g.eval v := by
  change (f.eval v && g.eval v || !f.eval v && !g.eval v) = true ↔ _
  cases f.eval v <;> cases g.eval v <;> simp

private def entry (v : Assignment) (e : SymbolicEntry) : TableEntry :=
  ⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩

private theorem same_entry (v : Assignment) (a b : SymbolicEntry) :
    (a.same b).eval v = true ↔ entry v a = entry v b := by
  change ((a.key.same b.key).eval v && ((a.quantite.same b.quantite).eval v &&
    (a.titulaire.same b.titulaire).eval v)) = true ↔ _
  simp only [Bool.and_eq_true, same_number, entry, TableEntry.mk.injEq]

private theorem constant_eval (a : Lin) (v : Assignment) (h : a.coeff.isEmpty = true) :
    a.eval v = a.bias := by
  have empty : a.coeff = [] := List.isEmpty_iff.mp h
  simp only [Lin.eval, empty]
  rfl

private theorem same_table (v : Assignment) (a b : SymbolicTable)
    (first : a.length.eval v ≤ 2) (second : b.length.eval v ≤ 2) :
    (a.same b).eval v = true ↔ tableEntries a v = tableEntries b v := by
  have entries : ∀ t : SymbolicTable, tableEntries t v =
      [entry v t.first, entry v t.second].take (t.length.eval v) := by
    intro t
    exact List.map_take ..
  rw [entries, entries]
  -- The first two conjuncts of every branch say that the lengths are equal.
  have lengths : (Formula.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)).eval v =
      true ↔ a.length.eval v = b.length.eval v := by
    change (decide (a.length.eval v ≤ b.length.eval v) &&
      decide (b.length.eval v ≤ a.length.eval v)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have listed : [entry v a.first, entry v a.second].take (a.length.eval v) =
        [entry v b.first, entry v b.second].take (b.length.eval v) ↔
      a.length.eval v = b.length.eval v ∧
        (1 ≤ a.length.eval v → entry v a.first = entry v b.first) ∧
        (2 ≤ a.length.eval v → entry v a.second = entry v b.second) := by
    generalize m : a.length.eval v = i at first ⊢
    generalize n : b.length.eval v = j at second ⊢
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp
  have active : ∀ i, (a.active i).eval v = decide (i + 1 ≤ a.length.eval v) := by
    intro i
    change decide ((Lin.const (i + 1)).eval v ≤ a.length.eval v) = _
    rfl
  rw [listed]
  unfold SymbolicTable.same
  dsimp only
  split <;> rename_i known
  all_goals
    have size : ∀ k, (if a.length.coeff.isEmpty = true then some a.length.bias
        else if b.length.coeff.isEmpty = true then some b.length.bias else none) = some k →
        a.length.eval v = b.length.eval v → a.length.eval v = k := by
      intro k found equal
      split at found
      · rename_i constant
        cases found
        exact constant_eval _ v constant
      · split at found
        · rename_i constant
          cases found
          rw [equal]
          exact constant_eval _ v constant
        · cases found
  · have zero := size _ known
    rw [lengths]
    exact ⟨fun equal => ⟨equal, fun h => by have := zero equal; omega,
      fun h => by have := zero equal; omega⟩, fun h => h.1⟩
  · have one := size _ known
    change ((Formula.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)).eval v &&
      (a.first.same b.first).eval v) = true ↔ _
    rw [Bool.and_eq_true, lengths, same_entry]
    exact ⟨fun h => ⟨h.1, fun _ => h.2, fun two => by have := one h.1; omega⟩,
      fun h => ⟨h.1, h.2.1 (by have := one h.1; omega)⟩⟩
  · rename_i k notZero notOne
    have many := size _ known
    change ((Formula.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)).eval v &&
      ((a.first.same b.first).eval v && (a.second.same b.second).eval v)) = true ↔ _
    simp only [Bool.and_eq_true, lengths, same_entry]
    have two : a.length.eval v = b.length.eval v → a.length.eval v = 2 := by
      intro equal
      have size := many equal
      have : k ≠ 0 := fun h => notZero h
      have : k ≠ 1 := fun h => notOne h
      omega
    exact ⟨fun h => ⟨h.1, fun _ => h.2.1, fun _ => h.2.2⟩,
      fun h => ⟨h.1, h.2.1 (by have := two h.1; omega), h.2.2 (by have := two h.1; omega)⟩⟩
  · change ((Formula.both (.test ⟨a.length, b.length⟩) (.test ⟨b.length, a.length⟩)).eval v &&
      (!(a.active 0).eval v || ((a.first.same b.first).eval v &&
        (!(a.active 1).eval v || (a.second.same b.second).eval v)))) = true ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', lengths, same_entry, active,
      decide_eq_false_iff_not]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (none | ⟨one, rest⟩)
      · exact ⟨fun h => (none h).elim, fun h => by omega⟩
      · refine ⟨fun _ => one, fun h => ?_⟩
        rcases rest with none | two
        · exact (none h).elim
        · exact two
    · intro h
      by_cases some : 1 ≤ a.length.eval v
      · refine .inr ⟨h.1 some, ?_⟩
        by_cases more : 2 ≤ a.length.eval v
        · exact .inr (h.2 more)
        · exact .inl more
      · exact .inl some

mutual
/-- `Sym.same` holds exactly when the values that its operands stand for are equal. -/
theorem same_eval (v : Assignment) : (x : Sym) → ∀ (ty : Ty) (y : Sym) (a b : Value),
    Denotes v ty x a → Denotes v ty y b → Short v ty x → Short v ty y →
    ((x.same y).eval v = true ↔ a = b)
  | .num n, ty, y, a, b, first, second, _, _ => by
    cases a <;> (try simp only [Denotes] at first) <;> try exact False.elim first
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | (subst first second
         exact (same_number v _ _).trans (by simp))
  | .flag f, ty, y, a, b, first, second, _, _ => by
    cases a <;> (try simp only [Denotes] at first) <;> try exact False.elim first
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | (subst first second
         exact (same_flag v _ _).trans (by simp))
  | .record name xs, ty, y, a, b, first, second, xs_short, ys_short => by
    cases ty <;> cases a <;> (try simp only [Denotes, and_false] at first) <;>
      try exact False.elim first
    rename_i record fields actual values
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | skip
    rename_i other ys otherActual others
    have left := first.1
    have right := second.1
    subst left right
    rw [Sym.same]
    by_cases names : name = other
    · subst names
      rw [ite_eq_left rfl]
      have inner := same_fields v xs fields ys values others first.2 second.2
        (by simpa only [Short] using xs_short) (by simpa only [Short] using ys_short)
      simpa only [Value.record.injEq, true_and] using inner
    · rw [ite_eq_right names]
      exact ⟨fun h => (Bool.noConfusion h),
        fun h => absurd (Value.record.inj h).1 names⟩
  | .table name t, ty, y, a, b, first, second, xs_short, ys_short => by
    cases a <;> (try simp only [Denotes] at first) <;> try exact False.elim first
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | skip
    rename_i other u otherActual others
    obtain ⟨left, rows⟩ := first
    obtain ⟨right, more⟩ := second
    subst left right rows more
    rw [Sym.same]
    by_cases names : name = other
    · subst names
      rw [ite_eq_left rfl]
      have inner := same_table v t u (by simpa only [Short] using xs_short)
        (by simpa only [Short] using ys_short)
      simpa only [Value.table.injEq, true_and] using inner
    · rw [ite_eq_right names]
      exact ⟨fun h => (Bool.noConfusion h), fun h => absurd (Value.table.inj h).1 names⟩
  | .success x, ty, y, a, b, first, second, xs_short, ys_short => by
    cases ty <;> cases a <;> (try simp only [Denotes] at first) <;> try exact False.elim first
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | skip
    rw [Sym.same]
    have inner := same_eval v x _ _ _ _ first second (by simpa only [Short] using xs_short)
      (by simpa only [Short] using ys_short)
    simpa only [Value.success.injEq] using inner
  | .failure i, ty, y, a, b, first, second, xs_short, ys_short => by
    cases ty <;> cases a <;> (try simp only [Denotes] at first) <;> try exact False.elim first
    cases y <;> cases b <;> (try simp only [Denotes] at second) <;> first
      | exact False.elim second
      | exact ⟨fun h => (Bool.noConfusion h), fun h => (nomatch h)⟩
      | skip
    rename_i payload reasons r j s
    simp only [Short] at xs_short ys_short
    rw [Sym.same]
    change (i == j) = true ↔ _
    rw [beq_iff_eq, Value.failure.injEq]
    constructor
    · rintro rfl
      rw [first] at second
      exact Option.some.inj second
    · rintro rfl
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd (by rw [first, second]) (ys_short i h)
      · exact h
      · exact absurd (by rw [first, second]) (xs_short j h)

private theorem same_fields (v : Assignment) : (xs : List (String × Sym)) →
    ∀ (fields : List (String × Ty)) (ys : List (String × Sym)) (a b : Values),
    DenotesFields v fields xs a → DenotesFields v fields ys b → ShortFields v fields xs →
    ShortFields v fields ys → (((model_private% sameFields) xs ys).eval v = true ↔ a = b)
  | [], fields, ys, a, b, first, second, _, _ => by
    cases a <;> (try simp only [DenotesFields] at first) <;> try exact False.elim first
    subst first
    rcases ys with _ | ⟨⟨_, _⟩, _⟩ <;> rcases b with _ | ⟨⟨_, _⟩, _⟩ <;>
      (try simp only [DenotesFields] at second) <;> try exact False.elim second
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | (k, x) :: xs, fields, ys, a, b, first, second, xs_short, ys_short => by
    rcases a with _ | ⟨⟨label, value⟩, a⟩ <;> (try simp only [DenotesFields] at first) <;>
      try exact False.elim first
    rcases fields with _ | ⟨⟨declared, ty⟩, fields⟩ <;> try exact False.elim first
    obtain ⟨rfl, here, there⟩ := first
    rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> rcases b with _ | ⟨⟨other, w⟩, b⟩ <;>
      (try simp only [DenotesFields] at second) <;> (try exact False.elim second) <;>
      try exact (List.cons_ne_nil _ _ second).elim
    have key := second.1
    subst key
    have there' := second.2.1
    have rest := second.2.2
    simp only [ShortFields] at xs_short ys_short
    change ((if k = l then Formula.both (x.same y) ((model_private% sameFields) xs ys)
      else .lit false).eval v = true) ↔ _
    by_cases names : k = l
    · subst names
      rw [ite_eq_left rfl]
      change ((x.same y).eval v && ((model_private% sameFields) xs ys).eval v) = true ↔ _
      rw [Bool.and_eq_true, same_eval v x ty y value w here there' xs_short.1 ys_short.1,
        same_fields v xs fields ys a b there rest xs_short.2 ys_short.2]
      simp only [List.cons.injEq, Prod.mk.injEq, true_and]
    · rw [ite_eq_right names]
      exact ⟨fun h => (Bool.noConfusion h),
        fun h => absurd (Prod.mk.inj (List.cons.inj h).1).1 names⟩
end

/-! ### The evaluator -/

private theorem visit_many (t : Token) (count : Nat) :
    Gives (fun _ => Pendula.Front.visit t count) () := by
  refine ⟨count, fun _ fuel _ enough => ?_⟩
  have some : ¬ fuel < count := by omega
  simp only [visit_run, some, ite_false]

private theorem entries_gives (t : Token) : ∀ xs ys : List TableEntry,
    Gives (fun _ => equalEntries t xs ys) (xs == ys)
  | [], [] => by simp only [equalEntries]; exact Gives.pure _
  | a :: xs, b :: ys => by
    simp only [equalEntries]
    refine (visit_many t 2).bind ?_
    rw [show (a :: xs == b :: ys) = (a == b && xs == ys) from rfl]
    cases a == b
    · exact Gives.pure _
    · exact entries_gives t xs ys
  | [], _ :: _ => by
    simp only [equalEntries]
    exact (visit_many t 1).bind (Gives.pure false)
  | _ :: _, [] => by
    simp only [equalEntries]
    exact (visit_many t 1).bind (Gives.pure false)

/-- The evaluator's `=` answers whether the two values are equal, at some cost. -/
theorem equal_gives (t : Token) : ∀ a b : Value, Gives (fun _ => equalValues t a b) (a == b)
  | .table n xs, .table m ys => by
    simp only [equalValues]
    have both : (Value.table n xs == Value.table m ys) = (n == m && xs == ys) := by
      rw [Bool.eq_iff_iff]
      simp
    rw [both]
    cases n == m
    · exact Gives.pure _
    · exact entries_gives t xs ys
  | .success a, .success b => by
    simp only [equalValues]
    have inner : (Value.success a == Value.success b) = (a == b) := by
      rw [Bool.eq_iff_iff]
      simp
    rw [inner]
    exact equal_gives t a b
  | .num _, _ | .truth _, _ | .vector _, _ | .record _ _, _ | .failure _, _
  | .table _ _, .num _ | .table _ _, .truth _ | .table _ _, .vector _ | .table _ _, .record _ _
  | .table _ _, .success _ | .table _ _, .failure _ | .success _, .num _
  | .success _, .truth _ | .success _, .vector _ | .success _, .record _ _
  | .success _, .table _ _ | .success _, .failure _ => by
    simp only [equalValues]
    exact Gives.pure _

end Pendula.Proof
