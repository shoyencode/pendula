import Pendula.TranslationStatement

/-!
The coverage half of `Faithful` (issue #170): every well-typed input, with any two results
of the return type, has an assignment. The assignment is written out from the types, and
read back by `inputs` and `candidate`.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

local elab "evaluator_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "replay_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId))

local elab "replay_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.ReplayCore (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "core_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Core (`Pendula.Front ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- The types that an assignment can hold: what `fromSlots` reads with scalar leaves. -/
inductive Plain : Ty → Prop
  | i32 : Plain .i32
  | bool : Plain .bool
  | record (name : String) (fields : List (String × Ty)) : fields ≠ [] →
      (∀ f ∈ fields, Plain f.2) → Plain (.record name fields)
  | table (name layout : String) : Plain (.table name TableLayout.capacity layout)

/-- What a result type can be. -/
def PlainOutput : Ty → Prop
  | .outcome payload _ => Plain payload
  | ty => Plain ty

theorem width_i32 : Ty.width .i32 = 1 := by
  unfold Ty.width
  rw [core_unfolded% Ty.measure]

theorem width_bool : Ty.width .bool = 1 := by
  unfold Ty.width
  rw [core_unfolded% Ty.measure]

theorem width_record (name : String) (fields : List (String × Ty)) :
    Ty.width (.record name fields) = (fields.map fun f => f.2.width).sum := by
  unfold Ty.width
  rw [core_unfolded% Ty.measure]
  simp only [Nat.zero_add]

theorem width_table (name : String) (capacity : Nat) (layout : String) :
    Ty.width (.table name capacity layout) = TableLayout.width capacity := by
  unfold Ty.width
  rw [core_unfolded% Ty.measure]
  simp only [Nat.zero_add]

theorem width_outcome (payload : Ty) (reasons : List String) :
    Ty.width (.outcome payload reasons) = payload.width + 1 := by
  unfold Ty.width
  rw [core_unfolded% Ty.measure]

def zeroSlot : Nat := TableLayout.zeroI32

def intSlot (n : Int) : Nat := (n + 2147483648).toNat

def entrySlots (e : TableEntry) : List Nat := [intSlot e.key, intSlot e.quantite, intSlot e.titulaire]

mutual
/-- The slots that hold `x`, of type `ty`. -/
def enc : Ty → Value → List Nat
  | .record _ fields, .record _ values => encFields fields values
  | .table .., .table _ entries =>
    entries.length :: entries.flatMap entrySlots ++
      List.replicate (3 * (TableLayout.capacity - entries.length)) zeroSlot
  | _, .num n => [intSlot n]
  | _, .truth b => [if b then 1 else 0]
  | _, _ => []
def encFields : List (String × Ty) → Values → List Nat
  | (_, ty) :: fields, (_, x) :: values => enc ty x ++ encFields fields values
  | _, _ => []
end

/-- Some value of a type, to fill the payload of an error. -/
def dflt : Ty → Value
  | .bool => .truth false
  | .record name fields => .record name (fields.attach.map fun f => (f.val.1, dflt f.val.2))
  | .table name .. => .table name []
  | _ => .num 0
termination_by ty => sizeOf ty
decreasing_by
  have := List.sizeOf_lt_of_mem f.property
  obtain ⟨⟨label, ty⟩, _⟩ := f
  simp only [Prod.mk.sizeOf_spec, Ty.record.sizeOf_spec] at this ⊢
  omega

private theorem matches_eq (ty : Ty) (x : Value) :
    (evaluator_private% valueMatches) ty x =
      match ty, x with
      | .i32, .num n => fitsI32 n
      | .vector, .vector items => items.size ≤ maxVectorItems && items.all fitsI32
      | .bool, .truth _ => true
      | .record name fields, .record actual values =>
        name == actual && (evaluator_private% fieldsMatch) fields values
      | .table name capacity _, .table actual entries =>
        name == actual && TableEntry.valid capacity entries
      | .outcome ty _, .success x => (evaluator_private% valueMatches) ty x
      | .outcome _ reasons, .failure reason => reasons.contains reason
      | _, _ => false := by
  rw [evaluator_unfolded% valueMatches]
  rfl

private theorem fields_cons (label k : String) (ty : Ty) (x : Value) (fields : List (String × Ty))
    (values : Values) :
    (evaluator_private% fieldsMatch) ((label, ty) :: fields) ((k, x) :: values) =
      (label == k && (evaluator_private% valueMatches) ty x &&
        (evaluator_private% fieldsMatch) fields values) := by
  rw [evaluator_unfolded% fieldsMatch]

private theorem fields_nil (values : Values)
    (h : (evaluator_private% fieldsMatch) [] values = true) : values = [] := by
  rw [evaluator_unfolded% fieldsMatch] at h
  cases values with
  | nil => rfl
  | cons => cases h

private theorem fields_some (f : String × Ty) (fields : List (String × Ty)) (values : Values)
    (h : (evaluator_private% fieldsMatch) (f :: fields) values = true) :
    ∃ x rest, values = (f.1, x) :: rest ∧ (evaluator_private% valueMatches) f.2 x = true ∧
      (evaluator_private% fieldsMatch) fields rest = true := by
  obtain ⟨label, ty⟩ := f
  cases values with
  | nil => rw [evaluator_unfolded% fieldsMatch] at h; cases h
  | cons head rest =>
    obtain ⟨k, x⟩ := head
    rw [fields_cons] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨x, rest, by rw [h.1.1], h.1.2, h.2⟩

private abbrev reader (v : Assignment) :=
  fromSlots ((replay_private% scalar) v) Value.record ((replay_private% tableValue) v)

private theorem decoded {n : Int} (fits : fitsI32 n = true) :
    (intSlot n : Int) - 2147483648 = n := by
  have bounds : -2147483648 ≤ n ∧ n ≤ 2147483647 := by simpa [fitsI32] using fits
  unfold intSlot
  omega

private theorem encoded {n : Int} (fits : fitsI32 n = true) : intSlot n ≤ 4294967295 := by
  have bounds : -2147483648 ≤ n ∧ n ≤ 2147483647 := by simpa [fitsI32] using fits
  unfold intSlot
  omega

private theorem read_i32 (pre post : List Nat) (n : Int) (h : fitsI32 n = true) :
    (reader (pre ++ [intSlot n] ++ post) .i32).run pre.length =
      .ok (.num n, pre.length + 1) := by
  unfold reader fromSlots
  simp [StateT.run_bind, liftExcept, replay_unfolded% scalar, encoded h]
  simp only [pure, Except.pure, decoded h]
  rfl

private theorem read_bool (pre post : List Nat) (b : Bool) :
    (reader (pre ++ [if b then 1 else 0] ++ post) .bool).run pre.length =
      .ok (.truth b, pre.length + 1) := by
  unfold reader fromSlots
  cases b <;> simp [StateT.run_bind, liftExcept, replay_unfolded% scalar] <;> rfl

private theorem read_table (pre post : List Nat) (name layout : String)
    (entries : List TableEntry) (h : TableEntry.valid TableLayout.capacity entries = true) :
    (reader (pre ++ enc (.table name TableLayout.capacity layout) (.table name entries) ++ post)
        (.table name TableLayout.capacity layout)).run pre.length =
      .ok (.table name entries, pre.length + TableLayout.width TableLayout.capacity) := by
  unfold reader fromSlots
  simp only [enc, TableLayout.capacity, beq_self_eq_true, ite_true, pure_bind, StateT.run_bind,
    StateT.run_get, StateT.run_set, liftExcept]
  match entries, h with
  | [], _ =>
    simp [replay_unfolded% tableValue, Std.Legacy.Range.forIn_eq_forIn_range', List.range',
      TableLayout.capacity, TableLayout.entryOffset, TableLayout.zeroI32, zeroSlot,
      List.getElem?_append_right, Nat.add_assoc]
    rfl
  | [a], h =>
    simp [TableEntry.valid, TableLayout.capacity] at h
    obtain ⟨⟨ka, qa⟩, ha⟩ := h
    simp [replay_unfolded% tableValue, Std.Legacy.Range.forIn_eq_forIn_range', List.range',
      TableLayout.capacity, TableLayout.entryOffset, TableLayout.zeroI32, zeroSlot, entrySlots,
      List.getElem?_append_right, Nat.add_assoc, encoded ka, encoded qa, encoded ha]
    simp only [decoded ka, decoded qa, decoded ha]
    rfl
  | [a, b], h =>
    simp [TableEntry.valid, TableLayout.capacity] at h
    obtain ⟨⟨⟨⟨ka, qa⟩, ha⟩, ⟨kb, qb⟩, hb⟩, sorted⟩ := h
    have order : intSlot a.key < intSlot b.key := by
      have one := decoded ka
      have two := decoded kb
      omega
    simp [replay_unfolded% tableValue, Std.Legacy.Range.forIn_eq_forIn_range', List.range',
      TableLayout.capacity, TableLayout.entryOffset, TableLayout.zeroI32, zeroSlot, entrySlots,
      List.getElem?_append_right, Nat.add_assoc, encoded ka, encoded qa, encoded ha, encoded kb,
      encoded qb, encoded hb, order]
    simp only [decoded ka, decoded qa, decoded ha, decoded kb, decoded qb, decoded hb]
    rfl
  | a :: b :: c :: rest, h =>
    simp [TableEntry.valid, TableLayout.capacity] at h

/-- A value of a plain type, written by `enc`, is read back wherever it stands. -/
theorem read_enc {ty : Ty} (plain : Plain ty) : ∀ (x : Value),
    (evaluator_private% valueMatches) ty x = true →
    (enc ty x).length = ty.width ∧ ∀ pre post : List Nat,
      (reader (pre ++ enc ty x ++ post) ty).run pre.length = .ok (x, pre.length + ty.width) := by
  induction plain with
  | i32 =>
    intro x h
    rw [matches_eq] at h
    cases x <;> try cases h
    rename_i n
    refine ⟨by simp [enc, width_i32], fun pre post => ?_⟩
    rw [width_i32]
    simpa only [enc] using read_i32 pre post n h
  | bool =>
    intro x h
    rw [matches_eq] at h
    cases x <;> try cases h
    rename_i b
    refine ⟨by simp [enc, width_bool], fun pre post => ?_⟩
    rw [width_bool]
    simpa only [enc] using read_bool pre post b
  | table name layout =>
    intro x h
    rw [matches_eq] at h
    cases x <;> try cases h
    rename_i actual entries
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, valid⟩ := h
    refine ⟨?_, fun pre post => ?_⟩
    · have size : entries.length ≤ 2 := by
        simp [TableEntry.valid, TableLayout.capacity] at valid
        exact of_decide_eq_true valid.1.1
      have flat : (entries.flatMap entrySlots).length = 3 * entries.length := by
        clear valid size
        induction entries with
        | nil => rfl
        | cons e rest ih => simp [entrySlots, ih]; omega
      simp [enc, width_table, TableLayout.width, TableLayout.entryOffset, TableLayout.capacity,
        flat]
      omega
    · rw [width_table]
      exact read_table pre post name layout entries valid
  | record name fields nonempty _ ih =>
    intro x h
    rw [matches_eq] at h
    cases x <;> try cases h
    rename_i actual values
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, all⟩ := h
    have list : ∀ (fs : List (String × Ty)), (∀ f ∈ fs, f ∈ fields) → ∀ (values : Values),
        (evaluator_private% fieldsMatch) fs values = true →
        (encFields fs values).length = (fs.map fun f => f.2.width).sum ∧
        ∀ pre post : List Nat, (fromSlots.readFields ((replay_private% scalar)
            (pre ++ encFields fs values ++ post)) Value.record
            ((replay_private% tableValue) (pre ++ encFields fs values ++ post)) fs).run pre.length =
          .ok (values, pre.length + (fs.map fun f => f.2.width).sum) := by
      intro fs
      induction fs with
      | nil =>
        intro _ values h
        rw [fields_nil values h]
        exact ⟨rfl, fun _ _ => rfl⟩
      | cons f rest more =>
        intro inside values h
        obtain ⟨y, ys, rfl, first, others⟩ := fields_some f rest values h
        obtain ⟨len, here⟩ := ih f (inside f List.mem_cons_self) y first
        obtain ⟨lens, there⟩ := more (fun g m => inside g (List.mem_cons_of_mem _ m)) ys others
        obtain ⟨label, ty⟩ := f
        refine ⟨by simp [encFields, len, lens], fun pre post => ?_⟩
        have one := here pre (encFields rest ys ++ post)
        have two := there (pre ++ enc ty y) post
        have shape : pre ++ encFields ((label, ty) :: rest) ((label, y) :: ys) ++ post =
            pre ++ enc ty y ++ (encFields rest ys ++ post) := by simp [encFields]
        have shape' : pre ++ enc ty y ++ encFields rest ys ++ post =
            pre ++ enc ty y ++ (encFields rest ys ++ post) := by simp
        rw [shape]
        rw [shape'] at two
        unfold reader at one
        simp only [List.length_append, len] at two
        simp only [fromSlots.readFields, StateT.run_bind, one]
        simp only [Bind.bind, Except.bind]
        rw [two]
        simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
        rfl
    obtain ⟨len, read⟩ := list fields (fun _ m => m) values all
    refine ⟨by simpa [enc, width_record] using len, fun pre post => ?_⟩
    have empty : fields.isEmpty = false := by cases fields <;> simp_all
    unfold reader fromSlots
    simp only [enc, empty, Bool.false_eq_true, ite_false, StateT.run_bind,
      read pre post, width_record]
    rfl

/-- Every plain type has a value. -/
theorem dflt_matches {ty : Ty} (plain : Plain ty) :
    (evaluator_private% valueMatches) ty (dflt ty) = true := by
  induction plain with
  | i32 => unfold dflt; rw [matches_eq]; decide
  | bool => unfold dflt; rw [matches_eq]
  | table name layout =>
    unfold dflt; rw [matches_eq]
    simp [TableEntry.valid]
  | record name fields _ _ ih =>
    unfold dflt; rw [matches_eq]
    simp only [beq_self_eq_true, Bool.true_and]
    rw [List.attach_map_val (f := fun f : String × Ty => (f.1, dflt f.2))]
    have list : ∀ fs : List (String × Ty), (∀ f ∈ fs, f ∈ fields) →
        (evaluator_private% fieldsMatch) fs (fs.map fun x => (x.1, dflt x.2)) = true := by
      intro fs
      induction fs with
      | nil => intro _; rw [evaluator_unfolded% fieldsMatch]; rfl
      | cons f rest more =>
        intro inside
        obtain ⟨label, ty⟩ := f
        rw [List.map_cons, fields_cons, ih _ (inside _ List.mem_cons_self),
          more fun g m => inside g (List.mem_cons_of_mem _ m)]
        simp
    exact list fields fun _ m => m

end Pendula.Proof
