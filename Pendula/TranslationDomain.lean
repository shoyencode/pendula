import Pendula.TranslationTypes
import Pendula.TranslationLemmas

/-!
What the bounds of the symbolic inputs say: on an assignment that meets them, the slots
are read back, once the missing ones are written as zeros. Used for the third part of
`Faithful` (issue #170): what a model accepts stands for inputs.
-/

set_option autoImplicit false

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

local elab "logic_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Logic (`Pendula.Proof ++ n.getId))

local elab "logic_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Logic (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- A slot that the assignment does not give counts as zero. -/
def slot (v : Assignment) (i : Nat) : Nat := v[i]?.getD 0

private theorem dot_unit (i : Nat) : ∀ v : Assignment,
    (logic_private% Lin.dot) (List.replicate i 0 ++ [1]) v = slot v i := by
  induction i with
  | zero =>
    intro v
    cases v with
    | nil => rw [logic_unfolded% Lin.dot]; rfl
    | cons x xs =>
      rw [logic_unfolded% Lin.dot]
      change x * 1 + (logic_private% Lin.dot) [] xs = x
      rw [logic_unfolded% Lin.dot, Nat.mul_one, Nat.add_zero]
  | succ i ih =>
    intro v
    cases v with
    | nil => rw [logic_unfolded% Lin.dot]; rfl
    | cons x xs =>
      rw [logic_unfolded% Lin.dot]
      change x * 0 + (logic_private% Lin.dot) (List.replicate i 0 ++ [1]) xs = slot xs i
      rw [ih xs, Nat.mul_zero, Nat.zero_add]

private theorem dot_padded (k : Nat) : ∀ (coeff : List Nat) (v : Assignment),
    (logic_private% Lin.dot) coeff (v ++ List.replicate k 0) = (logic_private% Lin.dot) coeff v := by
  have zeros : ∀ (coeff : List Nat) (k : Nat),
      (logic_private% Lin.dot) coeff (List.replicate k 0) = 0 := by
    intro coeff
    induction coeff with
    | nil => intro k; rw [logic_unfolded% Lin.dot]
    | cons c cs ih =>
      intro k
      cases k with
      | zero => rw [logic_unfolded% Lin.dot]; rfl
      | succ k =>
        rw [List.replicate_succ, logic_unfolded% Lin.dot]
        change 0 * c + (logic_private% Lin.dot) cs (List.replicate k 0) = 0
        rw [ih k, Nat.zero_mul]
  intro coeff
  induction coeff with
  | nil => intro v; rw [logic_unfolded% Lin.dot, logic_unfolded% Lin.dot]
  | cons c cs ih =>
    intro v
    cases v with
    | nil =>
      rw [List.nil_append, zeros, logic_unfolded% Lin.dot]
    | cons x xs =>
      rw [List.cons_append, logic_unfolded% Lin.dot]
      change x * c + (logic_private% Lin.dot) cs (xs ++ List.replicate k 0) =
        (logic_private% Lin.dot) (c :: cs) (x :: xs)
      rw [ih xs]
      conv => rhs; rw [logic_unfolded% Lin.dot]

/-- A formula does not see zeros written after an assignment. -/
theorem eval_padded (v : Assignment) (k : Nat) (f : Formula) :
    f.eval (v ++ List.replicate k 0) = f.eval v := by
  have linear : ∀ a : Lin, a.eval (v ++ List.replicate k 0) = a.eval v := by
    intro a
    change a.bias + (logic_private% Lin.dot) a.coeff _ = a.bias + (logic_private% Lin.dot) a.coeff v
    rw [dot_padded]
  induction f with
  | lit b => rfl
  | test r => simp only [Formula.eval, linear]
  | both a b left right => simp only [Formula.eval, left, right]
  | either a b left right => simp only [Formula.eval, left, right]
  | neg a ih => simp only [Formula.eval, ih]

theorem eval_var (i : Nat) (v : Assignment) : (Lin.var i).eval v = slot v i := by
  change 0 + (logic_private% Lin.dot) (List.replicate i 0 ++ [1]) v = slot v i
  rw [dot_unit, Nat.zero_add]

theorem eval_const (n : Nat) (v : Assignment) : (Lin.const n).eval v = n := by
  change n + (logic_private% Lin.dot) [] v = n
  rw [logic_unfolded% Lin.dot, Nat.add_zero]

private theorem value_input (i : Nat) (v : Assignment) :
    (Number.input i).value v = (slot v i : Int) - 2147483648 := by
  simp only [Number.input, Number.value, eval_var, eval_const, Int.ofNat_eq_natCast]
  rfl

private theorem same_value (a b : Number) (v : Assignment) (h : (a.same b).eval v = true) :
    a.value v = b.value v := by
  change ((a.le b).eval v && (b.le a).eval v) = true at h
  rw [Number.eval_le, Number.eval_le] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A slot that holds an `I32`. -/
private theorem small_of_inRange (i : Nat) (v : Assignment)
    (h : (Number.input i).inRange.eval v = true) : slot v i ≤ 4294967295 := by
  rw [Number.eval_inRange, value_input] at h
  have bounds : -2147483648 ≤ (slot v i : Int) - 2147483648 ∧
      (slot v i : Int) - 2147483648 ≤ 2147483647 := by simpa [fitsI32] using h
  omega

private theorem zero_of_same (i : Nat) (v : Assignment)
    (h : ((Number.input i).same (.const 0)).eval v = true) : slot v i = TableLayout.zeroI32 := by
  have same := same_value _ _ _ h
  rw [value_input, Number.value_const] at same
  unfold TableLayout.zeroI32
  omega

/-- The slot of an assignment, written with zeros for those that are missing. -/
theorem written (v : Assignment) (k i : Nat) (inside : i < (v ++ List.replicate k 0).length) :
    (v ++ List.replicate k 0)[i]? = some (slot v i) := by
  unfold slot
  by_cases h : i < v.length
  · simp [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · simp only [List.length_append, List.length_replicate] at inside
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
    rfl

def entryAt (slot' i : Nat) : SymbolicEntry :=
  ⟨.input (slot' + TableLayout.entryOffset i), .input (slot' + TableLayout.entryOffset i + 1),
    .input (slot' + TableLayout.entryOffset i + 2)⟩

def tableAt (s : Nat) : SymbolicTable := ⟨.var s, entryAt s 0, entryAt s 1⟩

/-- What a valid table says of its slots. -/
private theorem valid_slots (v : Assignment) (s : Nat) (h : (tableAt s).valid.eval v = true) :
    slot v s ≤ 2 ∧
    (∀ j, j < 3 * slot v s → slot v (s + 1 + j) ≤ 4294967295) ∧
    (∀ j, 3 * slot v s ≤ j → j < 6 → slot v (s + 1 + j) = TableLayout.zeroI32) ∧
    (slot v s = 2 → slot v (s + 1) < slot v (s + 4)) := by
  simp only [SymbolicTable.valid, tableAt, Formula.eval, SymbolicTable.active,
    SymbolicEntry.same, SymbolicEntry.inRange, SymbolicEntry.zero, entryAt,
    TableLayout.entryOffset, eval_var, eval_const, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Nat.mul_zero, Nat.mul_one,
    Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨short, h⟩ := h
  refine ⟨short, ?_⟩
  rcases h with ⟨none, ⟨k0, q0, h0⟩, k1, q1, h1⟩ | ⟨one, ⟨k0, q0, h0⟩, rest⟩
  · have empty : slot v s = 0 := by omega
    have z0 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from k0)
    have z1 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from q0)
    have z2 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from h0)
    have z3 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from k1)
    have z4 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from q1)
    have z5 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from h1)
    refine ⟨fun j hj => by omega, fun j _ hj => ?_, by omega⟩
    match j, hj with
    | 0, _ => exact z0
    | 1, _ => exact z1
    | 2, _ => exact z2
    | 3, _ => exact z3
    | 4, _ => exact z4
    | 5, _ => exact z5
  · have a0 := small_of_inRange _ _ k0
    have a1 := small_of_inRange _ _ q0
    have a2 := small_of_inRange _ _ h0
    rcases rest with ⟨single, k1, q1, h1⟩ | ⟨two, ⟨k1, q1, h1⟩, sorted⟩
    · have only : slot v s = 1 := by omega
      have z3 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from k1)
      have z4 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from q1)
      have z5 := zero_of_same _ _ (show ((Number.input _).same (.const 0)).eval v = true from h1)
      refine ⟨fun j hj => ?_, fun j low hj => ?_, by omega⟩
      · match j, (show j < 3 by omega) with
        | 0, _ => exact a0
        | 1, _ => exact a1
        | 2, _ => exact a2
      · match j, hj, (show 3 ≤ j by omega) with
        | 3, _, _ => exact z3
        | 4, _, _ => exact z4
        | 5, _, _ => exact z5
    · have both : slot v s = 2 := by omega
      have b0 := small_of_inRange _ _ k1
      have b1 := small_of_inRange _ _ q1
      have b2 := small_of_inRange _ _ h1
      refine ⟨fun j hj => ?_, fun j low hj => by omega, fun _ => ?_⟩
      · match j, (show j < 6 by omega) with
        | 0, _ => exact a0
        | 1, _ => exact a1
        | 2, _ => exact a2
        | 3, _ => exact b0
        | 4, _ => exact b1
        | 5, _ => exact b2
      · rw [Number.eval_le, value_input, value_input] at sorted
        have order := of_decide_eq_false sorted
        omega

theorem read_table (v : Assignment) (k s : Nat) (name : String)
    (h : (tableAt s).valid.eval v = true)
    (long : s + TableLayout.width TableLayout.capacity ≤ (v ++ List.replicate k 0).length) :
    ∃ x, (replay_private% tableValue) (v ++ List.replicate k 0) name s = .ok x := by
  obtain ⟨short, small, zeros, sorted⟩ := valid_slots v s h
  change s + 7 ≤ _ at long
  have at0 := written v k s (by omega)
  have at' : ∀ j, j < 6 → (v ++ List.replicate k 0)[s + 1 + j]? = some (slot v (s + 1 + j)) :=
    fun j hj => written v k _ (by omega)
  have a0 := at' 0 (by omega)
  have a1 := at' 1 (by omega)
  have a2 := at' 2 (by omega)
  have a3 := at' 3 (by omega)
  have a4 := at' 4 (by omega)
  have a5 := at' 5 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5
  rw [replay_unfolded% tableValue]
  rcases (show slot v s = 0 ∨ slot v s = 1 ∨ slot v s = 2 by omega) with n | n | n
  · have z : ∀ j, j < 6 → slot v (s + 1 + j) = 2147483648 :=
      fun j hj => zeros j (by omega) hj
    have z0 := z 0 (by omega); have z1 := z 1 (by omega); have z2 := z 2 (by omega)
    have z3 := z 3 (by omega); have z4 := z 4 (by omega); have z5 := z 5 (by omega)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at z0 z1 z2 z3 z4 z5
    simp [at0, n, a0, a1, a2, a3, a4, a5, z0, z1, z2, z3, z4, z5,
      Std.Legacy.Range.forIn_eq_forIn_range', List.range', TableLayout.capacity,
      TableLayout.entryOffset, TableLayout.zeroI32, Nat.add_assoc]
    exact ⟨_, rfl⟩
  · have z : ∀ j, 3 ≤ j → j < 6 → slot v (s + 1 + j) = 2147483648 :=
      fun j low hj => zeros j (by omega) hj
    have z3 := z 3 (by omega) (by omega); have z4 := z 4 (by omega) (by omega)
    have z5 := z 5 (by omega) (by omega)
    have b0 := small 0 (by omega); have b1 := small 1 (by omega); have b2 := small 2 (by omega)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at z3 z4 z5 b0 b1 b2
    simp [at0, n, a0, a1, a2, a3, a4, a5, z3, z4, z5, b0, b1, b2,
      Std.Legacy.Range.forIn_eq_forIn_range', List.range', TableLayout.capacity,
      TableLayout.entryOffset, TableLayout.zeroI32, Nat.add_assoc]
    exact ⟨_, rfl⟩
  · have order := sorted n
    have b0 := small 0 (by omega); have b1 := small 1 (by omega); have b2 := small 2 (by omega)
    have b3 := small 3 (by omega); have b4 := small 4 (by omega); have b5 := small 5 (by omega)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3 b4 b5
    simp [at0, n, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, order,
      Std.Legacy.Range.forIn_eq_forIn_range', List.range', TableLayout.capacity,
      TableLayout.entryOffset, TableLayout.zeroI32, Nat.add_assoc]
    exact ⟨_, rfl⟩

theorem run_of_bind {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {w w' : σ} {y : β} (h : (a >>= f).run w = .ok (y, w')) :
    ∃ x m, a.run w = .ok (x, m) ∧ (f x).run m = .ok (y, w') := by
  change (a w >>= fun p => f p.1 p.2) = _ at h
  cases ran : a w with
  | error e => rw [ran] at h; cases h
  | ok p => rw [ran] at h; exact ⟨p.1, p.2, ran, h⟩

theorem bounds_all (v : Assignment) (xs : List (String × Formula × Sym))
    (h : ((semantics% boundedBindings) xs).1.eval v = true) : ∀ x ∈ xs, x.2.1.eval v = true := by
  have fold : ∀ (ys : List (String × Formula × Sym)) (init : Formula),
      (ys.foldl (fun bounds x => .both bounds x.2.1) init).eval v = true →
        init.eval v = true ∧ ∀ x ∈ ys, x.2.1.eval v = true := by
    intro ys
    induction ys with
    | nil => intro _ h; exact ⟨h, fun _ m => nomatch m⟩
    | cons y rest ih =>
      intro init h
      obtain ⟨first, others⟩ := ih _ h
      simp only [Formula.eval, Bool.and_eq_true] at first
      refine ⟨first.1, fun x member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact first.2
      · exact others x member
  rw [semantics_unfolded% boundedBindings] at h
  exact (fold xs _ h).2

end Pendula.Proof
