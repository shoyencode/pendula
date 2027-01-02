import Pendula.TranslationInduction
import Pendula.TranslationBacked

/-!
What an assignment stands for: where the reader of witnesses finds a value, the symbol that the
translation reads at the same slots stands for it, and meets its bounds.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

local elab "replay_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

private theorem input_value (i : Nat) (v : Assignment) :
    (Number.input i).value v = (slot v i : Int) - 2147483648 := by
  simp only [Number.input, Number.value, eval_var, eval_const]
  rfl

private theorem entry_read (v : Assignment) (s i : Nat) (k q h : Nat)
    (first : v[s + TableLayout.entryOffset i]? = some k)
    (second : v[s + TableLayout.entryOffset i + 1]? = some q)
    (third : v[s + TableLayout.entryOffset i + 2]? = some h) :
    slot v (s + TableLayout.entryOffset i) = k ∧ slot v (s + TableLayout.entryOffset i + 1) = q ∧
      slot v (s + TableLayout.entryOffset i + 2) = h := by
  simp [slot, first, second, third]

private theorem table_valid (v : Assignment) (s : Nat) (a0 a1 a2 a3 a4 a5 n : Nat)
    (h0 : slot v s = n) (e0 : slot v (s + 1) = a0) (e1 : slot v (s + 2) = a1)
    (e2 : slot v (s + 3) = a2) (e3 : slot v (s + 4) = a3) (e4 : slot v (s + 5) = a4)
    (e5 : slot v (s + 6) = a5)
    (shape : (n = 0 ∧ (a0 = 2147483648 ∧ a1 = 2147483648 ∧ a2 = 2147483648) ∧
        (a3 = 2147483648 ∧ a4 = 2147483648 ∧ a5 = 2147483648)) ∨
      (n = 1 ∧ ((a0 ≤ 4294967295 ∧ a1 ≤ 4294967295) ∧ a2 ≤ 4294967295) ∧
        (a3 = 2147483648 ∧ a4 = 2147483648 ∧ a5 = 2147483648)) ∨
      (n = 2 ∧ ((a0 ≤ 4294967295 ∧ a1 ≤ 4294967295) ∧ a2 ≤ 4294967295) ∧
        ((a3 ≤ 4294967295 ∧ a4 ≤ 4294967295) ∧ a5 ≤ 4294967295) ∧ a0 < a3)) :
    (tableAt s).valid.eval v = true := by
  simp only [SymbolicTable.valid, tableAt, Formula.eval, SymbolicTable.active,
    SymbolicEntry.same, SymbolicEntry.inRange, SymbolicEntry.zero, entryAt,
    TableLayout.entryOffset, eval_var, eval_const, Number.same, Number.inRange, Number.eval_le,
    input_value, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
    h0, e0, e1, e2, e3, e4, e5]
  simp only [Number.value_const, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem table_reads (v : Assignment) (s : Nat) (name : String) (x : Value)
    (ran : (replay_private% tableValue) v name s = .ok x) :
    (tableAt s).valid.eval v = true ∧ (tableAt s).length.eval v ≤ 2 ∧
      ∃ entries, x = .table name entries ∧ entries = tableEntries (tableAt s) v ∧
        TableEntry.valid TableLayout.capacity entries = true := by
  rw [replay_unfolded% tableValue] at ran
  cases h0 : v[s]? with
  | none => rw [h0] at ran; cases ran
  | some n =>
    rw [h0] at ran
    have bound : n ≤ 2 := by
      by_cases h : n ≤ 2
      · exact h
      · exfalso
        simp [h, TableLayout.capacity, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          at ran
    simp [bound, Std.Legacy.Range.forIn_eq_forIn_range', List.range', TableLayout.capacity,
      TableLayout.entryOffset, TableLayout.zeroI32, Nat.add_assoc] at ran
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨a0, e0⟩ : ∃ a, v[s + 1]? = some a := by
        cases r : v[s + 1]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a1, e1⟩ : ∃ a, v[s + 2]? = some a := by
        cases r : v[s + 2]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a2, e2⟩ : ∃ a, v[s + 3]? = some a := by
        cases r : v[s + 3]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, e1, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e0, e1, e2] at ran
      by_cases c : a0 = 2147483648 ∧ a1 = 2147483648 ∧ a2 = 2147483648
      case neg => exfalso; simp [c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c, pure, Except.pure, bind, Except.bind] at ran
      obtain ⟨a3, e3⟩ : ∃ a, v[s + 4]? = some a := by
        cases r : v[s + 4]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a4, e4⟩ : ∃ a, v[s + 5]? = some a := by
        cases r : v[s + 5]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a5, e5⟩ : ∃ a, v[s + 6]? = some a := by
        cases r : v[s + 6]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, e4, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e3, e4, e5] at ran
      by_cases c' : a3 = 2147483648 ∧ a4 = 2147483648 ∧ a5 = 2147483648
      case neg => exfalso; simp [c', bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c', pure, Except.pure, bind, Except.bind, Functor.map, Except.map] at ran
      have count : slot v s = 0 := by simp [slot, h0]
      have s0 : slot v (s + 1) = a0 := by simp [slot, e0]
      have s1 : slot v (s + 2) = a1 := by simp [slot, e1]
      have s2 : slot v (s + 3) = a2 := by simp [slot, e2]
      have s3 : slot v (s + 4) = a3 := by simp [slot, e3]
      have s4 : slot v (s + 5) = a4 := by simp [slot, e4]
      have s5 : slot v (s + 6) = a5 := by simp [slot, e5]
      refine ⟨table_valid v s a0 a1 a2 a3 a4 a5 0 count s0 s1 s2 s3 s4 s5 (.inl ⟨rfl, c, c'⟩), ?_⟩
      have long : (tableAt s).length.eval v = 0 := by simp only [tableAt, eval_var]; exact count
      have same : tableEntries (tableAt s) v =
          (([(tableAt s).first, (tableAt s).second].take ((tableAt s).length.eval v)).map fun e =>
            (⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩ : TableEntry)) := rfl
      rw [long] at same
      simp only [List.take, List.map, tableAt, entryAt, TableLayout.entryOffset, Nat.mul_zero,
        Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, input_value, s0, s1, s2, s3, s4,
        s5] at same
      refine ⟨by omega, _, ran.symm, ?_, ?_⟩
      · exact same.symm
      · simp only [TableEntry.valid, TableLayout.capacity, fitsI32, List.length, List.all, List.zip,
          List.zipWith, List.tail, Bool.and_eq_true, decide_eq_true_eq]
        simp <;> omega
    · obtain ⟨a0, e0⟩ : ∃ a, v[s + 1]? = some a := by
        cases r : v[s + 1]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a1, e1⟩ : ∃ a, v[s + 2]? = some a := by
        cases r : v[s + 2]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a2, e2⟩ : ∃ a, v[s + 3]? = some a := by
        cases r : v[s + 3]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, e1, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e0, e1, e2] at ran
      by_cases c : (a0 ≤ 4294967295 ∧ a1 ≤ 4294967295) ∧ a2 ≤ 4294967295
      case neg => exfalso; simp [c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c, pure, Except.pure, bind, Except.bind] at ran
      obtain ⟨a3, e3⟩ : ∃ a, v[s + 4]? = some a := by
        cases r : v[s + 4]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a4, e4⟩ : ∃ a, v[s + 5]? = some a := by
        cases r : v[s + 5]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a5, e5⟩ : ∃ a, v[s + 6]? = some a := by
        cases r : v[s + 6]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, e4, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e3, e4, e5] at ran
      by_cases c' : a3 = 2147483648 ∧ a4 = 2147483648 ∧ a5 = 2147483648
      case neg => exfalso; simp [c', bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c', pure, Except.pure, bind, Except.bind, Functor.map, Except.map] at ran
      have count : slot v s = 1 := by simp [slot, h0]
      have s0 : slot v (s + 1) = a0 := by simp [slot, e0]
      have s1 : slot v (s + 2) = a1 := by simp [slot, e1]
      have s2 : slot v (s + 3) = a2 := by simp [slot, e2]
      have s3 : slot v (s + 4) = a3 := by simp [slot, e3]
      have s4 : slot v (s + 5) = a4 := by simp [slot, e4]
      have s5 : slot v (s + 6) = a5 := by simp [slot, e5]
      refine ⟨table_valid v s a0 a1 a2 a3 a4 a5 1 count s0 s1 s2 s3 s4 s5 (.inr (.inl ⟨rfl, c, c'⟩)), ?_⟩
      have long : (tableAt s).length.eval v = 1 := by simp only [tableAt, eval_var]; exact count
      have same : tableEntries (tableAt s) v =
          (([(tableAt s).first, (tableAt s).second].take ((tableAt s).length.eval v)).map fun e =>
            (⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩ : TableEntry)) := rfl
      rw [long] at same
      simp only [List.take, List.map, tableAt, entryAt, TableLayout.entryOffset, Nat.mul_zero,
        Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, input_value, s0, s1, s2, s3, s4,
        s5] at same
      refine ⟨by omega, _, ran.symm, ?_, ?_⟩
      · exact same.symm
      · simp only [TableEntry.valid, TableLayout.capacity, fitsI32, List.length, List.all, List.zip,
          List.zipWith, List.tail, Bool.and_eq_true, decide_eq_true_eq]
        simp <;> omega
    · obtain ⟨a0, e0⟩ : ∃ a, v[s + 1]? = some a := by
        cases r : v[s + 1]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a1, e1⟩ : ∃ a, v[s + 2]? = some a := by
        cases r : v[s + 2]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a2, e2⟩ : ∃ a, v[s + 3]? = some a := by
        cases r : v[s + 3]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e0, e1, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e0, e1, e2] at ran
      by_cases c : (a0 ≤ 4294967295 ∧ a1 ≤ 4294967295) ∧ a2 ≤ 4294967295
      case neg => exfalso; simp [c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c, pure, Except.pure, bind, Except.bind] at ran
      obtain ⟨a3, e3⟩ : ∃ a, v[s + 4]? = some a := by
        cases r : v[s + 4]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a4, e4⟩ : ∃ a, v[s + 5]? = some a := by
        cases r : v[s + 5]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      obtain ⟨a5, e5⟩ : ∃ a, v[s + 6]? = some a := by
        cases r : v[s + 6]? with
        | some a => exact ⟨a, rfl⟩
        | none => exfalso; simp only [e3, e4, r] at ran; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp only [e3, e4, e5] at ran
      by_cases c' : (a3 ≤ 4294967295 ∧ a4 ≤ 4294967295) ∧ a5 ≤ 4294967295
      case neg => exfalso; simp [c', bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [c', pure, Except.pure, bind, Except.bind, Functor.map, Except.map] at ran
      by_cases order : a0 < a3
      case neg => exfalso; simp [order, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, pure, Except.pure] at ran
      simp [order, pure, Except.pure, bind, Except.bind, Functor.map, Except.map] at ran
      have count : slot v s = 2 := by simp [slot, h0]
      have s0 : slot v (s + 1) = a0 := by simp [slot, e0]
      have s1 : slot v (s + 2) = a1 := by simp [slot, e1]
      have s2 : slot v (s + 3) = a2 := by simp [slot, e2]
      have s3 : slot v (s + 4) = a3 := by simp [slot, e3]
      have s4 : slot v (s + 5) = a4 := by simp [slot, e4]
      have s5 : slot v (s + 6) = a5 := by simp [slot, e5]
      refine ⟨table_valid v s a0 a1 a2 a3 a4 a5 2 count s0 s1 s2 s3 s4 s5 (.inr (.inr ⟨rfl, c, c', order⟩)), ?_⟩
      have long : (tableAt s).length.eval v = 2 := by simp only [tableAt, eval_var]; exact count
      have same : tableEntries (tableAt s) v =
          (([(tableAt s).first, (tableAt s).second].take ((tableAt s).length.eval v)).map fun e =>
            (⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩ : TableEntry)) := rfl
      rw [long] at same
      simp only [List.take, List.map, tableAt, entryAt, TableLayout.entryOffset, Nat.mul_zero,
        Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, input_value, s0, s1, s2, s3, s4,
        s5] at same
      refine ⟨by omega, _, ran.symm, ?_, ?_⟩
      · exact same.symm
      · simp only [TableEntry.valid, TableLayout.capacity, fitsI32, List.length, List.all, List.zip,
          List.zipWith, List.tail, Bool.and_eq_true, decide_eq_true_eq]
        simp <;> omega

local elab "evaluator_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

private theorem plain_not_math (ty : Ty) (plain : Plain ty) : ty ≠ .math := by
  cases plain <;> simp

private theorem all_bounds (v : Assignment) (xs : List (String × Formula × Sym))
    (h : ∀ x ∈ xs, x.2.1.eval v = true) :
    ((semantics% boundedBindings) xs).1.eval v = true := by
  have fold : ∀ (ys : List (String × Formula × Sym)) (init : Formula), init.eval v = true →
      (∀ x ∈ ys, x.2.1.eval v = true) →
      (ys.foldl (fun bounds x => .both bounds x.2.1) init).eval v = true := by
    intro ys
    induction ys with
    | nil => intro _ h _; exact h
    | cons y rest ih =>
      intro init first others
      refine ih _ ?_ (fun x m => others x (List.mem_cons_of_mem _ m))
      simp only [Formula.eval, first, others y List.mem_cons_self, Bool.and_self]
  rw [semantics_unfolded% boundedBindings]
  exact fold xs _ rfl h

private theorem run_leaf {α : Type} (leaf : Ty → Nat → Except String α)
    (record : String → List (String × α) → α) (table : String → Nat → Except String α) (ty : Ty)
    (scalar : ty = .i32 ∨ ty = .bool) (s : Nat) :
    (fromSlots leaf record table ty).run s = (leaf ty s).map fun x => (x, s + 1) := by
  rcases scalar with rfl | rfl <;>
    (unfold fromSlots; cases r : leaf _ s <;>
      simp [StateT.run_bind, liftExcept, r, Except.map, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, StateT.lift] <;>
      simp [StateT.run, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
        StateT.lift, StateT.pure, r, bind, Except.bind, pure, Except.pure])

/-- A symbolic input and the reading of the same slots. -/
theorem read_stands {ty : Ty} (plain : Plain ty) (v : Assignment) :
    ∀ (s s' t : Nat) (bounds : Formula) (sym : Sym) (x : Value),
      ((semantics% symbolic) ty).run s = .ok ((bounds, sym), s') →
      (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
        ty).run s = .ok (x, t) →
      t = s' ∧ bounds.eval v = true ∧ Stands v ty sym x := by
  induction plain with
  | i32 =>
    intro s s' t bounds sym x ran read
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    rw [run_leaf _ _ _ _ (.inl rfl)] at ran read
    simp [semantics_unfolded% scalar, Except.map] at ran
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
    rw [replay_unfolded% scalar] at read
    cases here : v[s]? with
    | none => rw [here] at read; cases read
    | some n =>
      rw [here] at read
      by_cases bound : n ≤ 4294967295
      case neg =>
        simp [bound, Except.map, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at read
      simp [bound, Except.map, bind, Except.bind, pure, Except.pure] at read
      obtain ⟨rfl, rfl⟩ := read
      have value : slot v s = n := by simp [slot, here]
      refine ⟨rfl, by simp [Formula.eval, eval_var, eval_const, value, bound], ?_, ?_, ?_⟩
      · simp only [Denotes, input_value, value]
      · refine .inr ?_
        rw [matches_eq]
        simp only [fitsI32, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · simp only [Short]
  | bool =>
    intro s s' t bounds sym x ran read
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    rw [run_leaf _ _ _ _ (.inr rfl)] at ran read
    simp [semantics_unfolded% scalar, Except.map] at ran
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
    rw [replay_unfolded% scalar] at read
    cases here : v[s]? with
    | none => rw [here] at read; cases read
    | some n =>
      rw [here] at read
      by_cases bound : n ≤ 1
      case neg =>
        simp [bound, Except.map, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at read
      simp [bound, Except.map, bind, Except.bind, pure, Except.pure] at read
      obtain ⟨rfl, rfl⟩ := read
      have value : slot v s = n := by simp [slot, here]
      refine ⟨rfl, by simp [Formula.eval, eval_var, eval_const, value, bound], ?_, ?_, ?_⟩
      · simp only [Denotes, Formula.eval, eval_var, eval_const, value]
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl
      · refine .inr ?_
        rw [matches_eq]
      · simp only [Short]
  | table name layout =>
    intro s s' t bounds sym x ran read
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran read
    simp [StateT.run_bind, liftExcept] at ran
    cases ran
    simp [StateT.run_bind, liftExcept] at read
    cases r : (replay_private% tableValue) v name s with
    | error e =>
      simp [r, bind, Except.bind, StateT.run, StateT.lift] at read
      cases read
    | ok y =>
      simp [r, bind, Except.bind, pure, Except.pure, StateT.run, StateT.lift] at read
      obtain ⟨rfl, rfl⟩ := read
      obtain ⟨valid, short, entries, shape, same, fine⟩ := table_reads v s name _ r
      subst shape
      refine ⟨rfl, valid, ?_, ?_, ?_⟩
      · exact ⟨rfl, same⟩
      · refine .inr ?_
        rw [matches_eq]
        simp [fine]
      · exact short
  | record name fields nonempty typed ih =>
    intro s s' t bounds sym x ran read
    have list : ∀ (fs : List (String × Ty)), (∀ f ∈ fs, f ∈ fields) → ∀ (s s' t : Nat) xs ys,
        (fromSlots.readFields (semantics% scalar)
          (fun name fields =>
            (((semantics% boundedBindings) fields).1,
              Sym.record name ((semantics% boundedBindings) fields).2))
          (fun name slot =>
            .ok ((tableAt slot).valid, .table name (tableAt slot))) fs).run s = .ok (xs, s') →
        (fromSlots.readFields ((replay_private% scalar) v) Value.record
          ((replay_private% tableValue) v) fs).run s = .ok (ys, t) →
        t = s' ∧ (∀ x ∈ xs, x.2.1.eval v = true) ∧
          DenotesFields v fs (xs.map fun (name, _, value) => (name, value)) ys ∧
          (evaluator_private% fieldsMatch) fs ys = true ∧
          ShortFields v fs (xs.map fun (name, _, value) => (name, value)) := by
      intro fs
      induction fs with
      | nil =>
        intro _ s s' t xs ys ran read
        cases ran
        cases read
        refine ⟨rfl, fun x m => absurd m List.not_mem_nil, by simp [DenotesFields], ?_,
          by simp [ShortFields]⟩
        rw [evaluator_unfolded% fieldsMatch]
      | cons g rest more =>
        intro inside s s' t xs ys ran read
        obtain ⟨label, ty⟩ := g
        rw [fromSlots.readFields] at ran read
        obtain ⟨⟨b, y⟩, mid, first, others⟩ := run_of_bind ran
        obtain ⟨zs, last, next, final⟩ := run_of_bind others
        cases final
        obtain ⟨value, mid', one, others'⟩ := run_of_bind read
        obtain ⟨values, last', two, final'⟩ := run_of_bind others'
        cases final'
        obtain ⟨rfl, bounded, stands⟩ := ih (label, ty) (inside _ List.mem_cons_self) s mid mid' b y
          value (by rw [semantics_unfolded% symbolic]; exact first) one
        obtain ⟨rfl, all, denotes, matched, short⟩ := more
          (fun h m => inside h (List.mem_cons_of_mem _ m)) _ _ _ zs values next two
        refine ⟨rfl, ?_, ⟨rfl, stands.denotes, denotes⟩, ?_, ⟨stands.short, short⟩⟩
        · intro z member
          rcases List.mem_cons.mp member with rfl | member
          · exact bounded
          · exact all z member
        · have head : (evaluator_private% valueMatches) ty value = true := by
            rcases stands.typed with ⟨math, _⟩ | head
            · exact absurd math (plain_not_math _ (typed (label, ty) (inside _ List.mem_cons_self)))
            · exact head
          rw [evaluator_unfolded% fieldsMatch]
          simp [head, matched]
    rw [semantics_unfolded% symbolic] at ran
    dsimp only at ran
    unfold fromSlots at ran read
    have empty : fields.isEmpty = false := by cases fields <;> simp_all
    simp only [empty, Bool.false_eq_true, ite_false] at ran read
    obtain ⟨xs, m, left, final⟩ := run_of_bind ran
    cases final
    obtain ⟨ys, n, right, final'⟩ := run_of_bind read
    cases final'
    obtain ⟨rfl, all, denotes, matched, short⟩ :=
      list fields (fun _ m => m) s _ _ xs ys left right
    rw [semantics_unfolded% boundedBindings]
    refine ⟨rfl, ?_, ⟨rfl, ?_⟩, ?_, ?_⟩
    · have := all_bounds v xs all
      rwa [semantics_unfolded% boundedBindings] at this
    · exact denotes
    · refine .inr ?_
      rw [matches_eq]
      simp [matched]
    · exact short

/-- The parameters and the reading of the same slots. -/
theorem read_params (v : Assignment) (params : List (Token × Ty)) :
    (∀ p ∈ params, Plain p.2) → ∀ (s s' t : Nat) xs ys,
      (params.mapM fun (id, ty) => do
        return (Token.text id, ← (semantics% symbolic) ty)).run s = .ok (xs, s') →
      (params.mapM fun (id, ty) => do
        return (Token.text id, ← fromSlots ((replay_private% scalar) v) Value.record
          ((replay_private% tableValue) v) ty)).run s = .ok (ys, t) →
      (∀ x ∈ xs, x.2.1.eval v = true) ∧
        Env v (params.map fun p => (p.1.text, p.2)) (xs.map fun (name, _, value) => (name, value))
          ys ∧
        ys.length = params.length ∧
        ∀ p ∈ params.zip (ys.map (·.2)), (evaluator_private% valueMatches) p.1.2 p.2 = true := by
  induction params with
  | nil =>
    intro _ s s' t xs ys ran read
    cases ran
    cases read
    exact ⟨fun x m => absurd m List.not_mem_nil, .nil, rfl, fun x m => absurd m List.not_mem_nil⟩
  | cons g rest more =>
    intro plain s s' t xs ys ran read
    obtain ⟨id, ty⟩ := g
    rw [List.mapM_cons] at ran read
    obtain ⟨x, mid, first, others⟩ := run_of_bind ran
    obtain ⟨zs, last, next, final⟩ := run_of_bind others
    cases final
    obtain ⟨⟨b, y⟩, m, left, made⟩ := run_of_bind first
    cases made
    obtain ⟨z, mid', first', others'⟩ := run_of_bind read
    obtain ⟨values, last', next', final'⟩ := run_of_bind others'
    cases final'
    obtain ⟨value, m', right, made'⟩ := run_of_bind first'
    cases made'
    have kind : Plain ty := plain (id, ty) List.mem_cons_self
    obtain ⟨rfl, bounded, stands⟩ := read_stands kind v s _ _ b y value left right
    obtain ⟨all, env, count, matched⟩ := more (fun p m => plain p (List.mem_cons_of_mem _ m))
      _ _ _ zs values next next'
    refine ⟨?_, .cons stands env, by simp [count], ?_⟩
    · intro w member
      rcases List.mem_cons.mp member with rfl | member
      · exact bounded
      · exact all w member
    · intro p member
      simp only [List.map_cons, List.zip_cons_cons] at member
      rcases List.mem_cons.mp member with rfl | member
      · rcases stands.typed with ⟨math, _⟩ | head
        · exact absurd math (plain_not_math _ kind)
        · exact head
      · exact matched p member

/-- The error tags of a result are tried one after the other. -/
private theorem run_choices (v : Assignment) (tag : Lin) (k : Nat) (hit : tag.eval v = k + 1)
    (rest : Flow) : ∀ count start, start ≤ k → k < start + count →
    ((List.range' start count).foldr (fun i choices =>
      Flow.branch (.test ⟨tag, .const (i + 1)⟩) (.stop (.returned (.failure i))) choices)
      rest).run v = .returned (.failure k) := by
  intro count
  induction count with
  | zero => intro start low high; omega
  | succ count ih =>
    intro start low high
    simp only [List.range'_succ, List.foldr_cons, Flow.run, Formula.eval, eval_const, hit]
    by_cases h : start = k
    · subst h
      simp
    · have no : ¬ k + 1 ≤ start + 1 := by omega
      simp only [no, decide_false, Bool.false_eq_true, ite_false]
      exact ih (start + 1) (by omega) (by omega)

private theorem read_value {ty : Ty} (plain : Plain ty) (v : Assignment) (slot' : Nat)
    (bounds : Formula) (sym : Sym) (value : Value)
    (symbol : (((semantics% symbolic) ty).run' slot') = .ok (bounds, sym))
    (read : (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
      ty).run' slot' = .ok value) :
    bounds.eval v = true ∧ Stands v ty sym value := by
  rw [StateT.run'_eq] at symbol read
  cases a : ((semantics% symbolic) ty).run slot' with
  | error e => rw [a] at symbol; cases symbol
  | ok first =>
    cases b : (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v) ty).run slot' with
    | error e => rw [b] at read; cases read
    | ok second =>
      obtain ⟨p, m⟩ := first
      obtain ⟨q, n⟩ := second
      rw [a] at symbol
      rw [b] at read
      cases symbol
      cases read
      exact (read_stands plain v slot' _ _ _ _ _ a b).2

/-- A result that an assignment holds, and the flow that the model reads at the same slots. -/
theorem read_candidate (d : Decl Ty) (plain : PlainOutput d.output)
    (distinct : ∀ payload reasons, d.output = .outcome payload reasons → reasons.Nodup)
    (v : Assignment) (right : Bool) (flow : Flow)
    (made : (semantics% alternatives) d.output
      (d.inputSlots + if right then d.resultSlots else 0) = .ok flow)
    (result : Value) (ran : candidate d v right = .ok result)
    (inRange : PayloadInRange d v right) :
    ∃ x, flow.run v = .returned x ∧ Stands v d.output x result := by
  unfold candidate at ran
  unfold PayloadInRange at inRange
  rw [semantics_unfolded% alternatives] at made
  generalize d.inputSlots + (if right then d.resultSlots else 0) = base at ran made inRange
  have plainCase : ∀ ty, Plain ty → ∀ bounds sym value,
      (((semantics% symbolic) ty).run' base) = .ok (bounds, sym) →
      (fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)
        ty).run' base = .ok value →
      bounds.eval v = true ∧ Stands v ty sym value :=
    fun ty kind bounds sym value a b => read_value kind v base bounds sym value a b
  have single : ∀ ty, Plain ty → d.output = ty → (∀ payload reasons, ty ≠ .outcome payload reasons) →
      (∀ name capacity layout, ty ≠ .table name capacity layout) →
      ∃ x, flow.run v = .returned x ∧ Stands v ty x result := by
    intro ty plainTy kind notOutcome notTable
    rw [kind] at ran made
    have symbolicMade : (((semantics% symbolic) ty).run' base >>= fun pair =>
        Except.ok (Flow.branch pair.1 (.stop (.returned pair.2)) (.stop .outside))) = .ok flow := by
      cases ty <;> first
        | exact made
        | exact absurd rfl (notOutcome _ _)
        | exact absurd rfl (notTable _ _ _)
    have readTy : (fromSlots ((replay_private% scalar) v) Value.record
        ((replay_private% tableValue) v) ty).run' base = .ok result := by
      cases ty <;> first
        | exact ran
        | exact absurd rfl (notOutcome _ _)
    cases symbol : ((semantics% symbolic) ty).run' base with
    | error e => rw [symbol] at symbolicMade; cases symbolicMade
    | ok pair =>
      obtain ⟨bounds, sym⟩ := pair
      rw [symbol] at symbolicMade
      cases symbolicMade
      obtain ⟨holds, stands⟩ := plainCase ty plainTy bounds sym result symbol readTy
      exact ⟨sym, by simp [Flow.run, holds], stands⟩
  cases kind : d.output with
  | outcome payload reasons =>
    rw [kind] at ran made inRange plain
    have kindPlain : Plain payload := plain
    simp only at ran made
    cases here : v[base + payload.width]? with
    | none => rw [here] at ran; cases ran
    | some tag =>
      rw [here] at ran
      simp only at ran
      have tagValue : (Lin.var (base + payload.width)).eval v = tag := by
        simp [eval_var, slot, here]
      cases symbol : ((semantics% symbolic) payload).run' base with
      | error e => rw [symbol] at made; cases made
      | ok pair =>
        obtain ⟨bounds, sym⟩ := pair
        rw [symbol] at made
        simp only [Bind.bind, Except.bind, List.forIn_pure_yield_eq_foldl, List.foldl_reverse,
          List.range_eq_range'] at made
        simp only [pure, Except.pure] at made
        have failed : tag ≠ 0 → ∀ reason, reasons[tag - 1]? = some reason →
            (List.foldr (fun i choices => Flow.branch (.test ⟨.var (base + payload.width),
              .const (i + 1)⟩) (.stop (.returned (.failure i))) choices) (Flow.stop .outside)
              (List.range' 0 reasons.length)).run v = .returned (.failure (tag - 1)) ∧
            Stands v (.outcome payload reasons) (.failure (tag - 1)) (.failure reason) := by
          intro other reason found
          have inside : tag - 1 < reasons.length := (List.getElem?_eq_some_iff.mp found).1
          refine ⟨run_choices v _ (tag - 1) (by omega) _ _ 0 (by omega) (by omega), found, ?_, ?_⟩
          · refine .inr ?_
            rw [matches_eq]
            simpa using List.mem_of_getElem? found
          · simp only [Short]
            intro j below same
            have nodup := distinct payload reasons kind
            have first : j < reasons.length := by omega
            rw [List.getElem?_eq_getElem first, List.getElem?_eq_getElem inside,
              Option.some.injEq] at same
            exact List.pairwise_iff_getElem.mp nodup j (tag - 1) first inside below same
        have succeeded : ∀ value, bounds.eval v = true → Stands v payload sym value →
            Stands v (.outcome payload reasons) (.success sym) (.success value) := by
          intro value _ stands
          refine ⟨stands.denotes, .inr ?_, stands.short⟩
          rw [matches_eq]
          rcases stands.typed with ⟨math, _⟩ | head
          · exact absurd math (plain_not_math _ kindPlain)
          · exact head
        by_cases zero : tag = 0
        · subst zero
          simp only [beq_self_eq_true, ite_true] at ran
          cases read : (fromSlots ((replay_private% scalar) v) Value.record
              ((replay_private% tableValue) v) payload).run' base with
          | error e => rw [read] at ran; cases ran
          | ok value =>
            rw [read] at ran
            cases ran
            obtain ⟨holds, stands⟩ := plainCase payload kindPlain bounds sym value symbol read
            have ok : Formula.eval v (.test ⟨.var (base + payload.width), .const 0⟩) = true := by
              simp [Formula.eval, tagValue, eval_const]
            refine ⟨.success sym, ?_, succeeded value holds stands⟩
            cases payload <;> cases made <;>
              simp [Flow.run, ok, holds, semantics_unfolded% ret]
        · have not : (tag == 0) = false := by simpa using zero
          simp only [not, Bool.false_eq_true, ite_false] at ran
          cases found : reasons[tag - 1]? with
          | none => rw [found] at ran; cases ran
          | some reason =>
            rw [found] at ran
            cases ran
            obtain ⟨chain, stands⟩ := failed zero reason found
            have ok : Formula.eval v (.test ⟨.var (base + payload.width), .const 0⟩) = false := by
              simp [Formula.eval, tagValue, eval_const, zero]
            refine ⟨.failure (tag - 1), ?_, stands⟩
            have holds : (∀ name capacity layout, payload ≠ .table name capacity layout) →
                bounds.eval v = true := by
              intro other
              have readable : ∃ x, (fromSlots ((replay_private% scalar) v) Value.record
                  ((replay_private% tableValue) v) payload).run' base = .ok x := by
                cases payload <;> first
                  | exact inRange
                  | exact absurd rfl (other _ _ _)
              obtain ⟨value, read⟩ := readable
              exact (plainCase payload kindPlain bounds sym value symbol read).1
            cases payload with
            | table name capacity layout =>
              cases made
              simp only [Flow.run, ok, Bool.false_eq_true, ite_false]
              exact chain
            | _ =>
              cases made
              simp only [Flow.run, holds (by intro _ _ _ h; cases h), ok, Bool.false_eq_true,
                ite_false, ite_true]
              exact chain
  | i32 => exact single .i32 .i32 kind (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
  | bool => exact single .bool .bool kind (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
  | math => rw [kind] at plain; cases plain
  | vector => rw [kind] at plain; cases plain
  | record name fields =>
    rw [kind] at plain
    exact single _ plain kind (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
  | table name capacity layout =>
    rw [kind] at plain made ran
    simp only at ran made
    cases symbol : ((semantics% symbolic) (.table name capacity layout)).run' base with
    | error e => rw [symbol] at made; cases made
    | ok pair =>
      obtain ⟨bounds, sym⟩ := pair
      rw [symbol] at made
      simp only [Bind.bind, Except.bind, pure, Except.pure] at made
      cases made
      obtain ⟨holds, stands⟩ := plainCase _ plain bounds sym result symbol ran
      exact ⟨sym, by simp [Flow.run, holds, semantics_unfolded% ret], stands⟩

end Pendula.Proof
