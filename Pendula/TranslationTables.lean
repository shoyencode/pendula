import Pendula.TranslationArguments

/-!
The induction (`Simulates`) over the two table operations that build no new table from an old one:
`tableEmpty` and `tableGet`, on tables of two entries.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "evaluator_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Eval (`Pendula.Front ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

/-! ### What the evaluator does on a sorted table of at most two entries -/

theorem visit_gives (t : Token) (count : Nat) :
    Gives (fun _ => Pendula.Front.visit t count) () := by
  refine ⟨count, fun _ fuel _ enough => ?_⟩
  have some : ¬ fuel < count := by omega
  simp only [visit_run, some, ite_false]

def entryOf (v : Assignment) (e : SymbolicEntry) : TableEntry :=
  ⟨e.key.value v, e.quantite.value v, e.titulaire.value v⟩

/-- A table that the evaluator can hold: at most two entries, of `I32`, by increasing key. -/
inductive Held : List TableEntry → Prop
  | none : Held []
  | one (a : TableEntry) : fitsI32 a.key = true → fitsI32 a.quantite = true →
      fitsI32 a.titulaire = true → Held [a]
  | two (a b : TableEntry) : fitsI32 a.key = true → fitsI32 a.quantite = true →
      fitsI32 a.titulaire = true → fitsI32 b.key = true → fitsI32 b.quantite = true →
      fitsI32 b.titulaire = true → a.key < b.key → Held [a, b]

theorem held_valid {capacity : Nat} {entries : List TableEntry}
    (h : TableEntry.valid capacity entries = true) (small : entries.length ≤ 2) : Held entries := by
  unfold TableEntry.valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, ranges⟩, sorted⟩ := h
  match entries, small, ranges, sorted with
  | [], _, _, _ => exact .none
  | [a], _, ranges, _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ranges
    exact .one a ranges.1.1 ranges.1.2 ranges.2
  | [a, b], _, ranges, sorted =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ranges
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil, Bool.and_true, decide_eq_true_eq] at sorted
    exact .two a b ranges.1.1.1 ranges.1.1.2 ranges.1.2 ranges.2.1.1 ranges.2.1.2 ranges.2.2 sorted

private theorem find_gives (t : Token) (key : Int) {entries : List TableEntry}
    (held : Held entries) :
    Gives (fun _ => findEntry t key entries) (entries.find? (·.key == key)) := by
  have step : ∀ (e : TableEntry) (rest : List TableEntry) (found : Option TableEntry),
      (e.key ≠ key → e.key ≤ key → Gives (fun _ => findEntry t key rest) found) →
      Gives (fun _ => findEntry t key (e :: rest))
        (if e.key = key then some e else if e.key > key then none else found) := by
    intro e rest found next
    simp only [findEntry]
    refine (visit_gives t 1).bind ?_
    by_cases same : e.key = key
    · simp only [same, beq_self_eq_true, ite_true]
      exact Gives.pure _
    · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, same]
      by_cases above : e.key > key
      · simp only [above, ite_true]
        exact Gives.pure _
      · simp only [above, ite_false]
        exact next same (by omega)
  have nil : Gives (fun _ => findEntry t key []) none := by
    simp only [findEntry]
    exact Gives.pure _
  cases held with
  | none => exact nil
  | one a =>
    have found := step a [] none (fun _ _ => nil)
    have same : [a].find? (·.key == key) =
        if a.key = key then some a else if a.key > key then none else none := by
      by_cases h : a.key = key <;> simp [h]
    rw [same]
    exact found
  | two a b _ _ _ _ _ _ sorted =>
    have found := step a [b] (if b.key = key then some b else if b.key > key then none else none)
      (fun _ _ => step b [] none (fun _ _ => nil))
    have same : [a, b].find? (·.key == key) =
        if a.key = key then some a else if a.key > key then none
        else if b.key = key then some b else if b.key > key then none else none := by
      by_cases first : a.key = key
      · simp [first]
      · by_cases second : b.key = key
        · have : ¬ a.key > key := by omega
          simp [first, second, this]
        · simp [first, second]
    rw [same]
    exact found

/-! ### What the translation builds -/

theorem branch_built {g : Formula} {y n out : Flow} {w w' : semantics% Work}
    (h : (semantics% tableBranch) g y n w = .ok (out, w')) : out = .branch g y n := by
  rw [(semantics_unfolded% tableBranch)] at h
  obtain ⟨_, _, _, h⟩ := started h
  cases h
  rfl

theorem value_built {name : String} {contents : SymbolicTable} {success : Bool}
    {out : Flow} {w w' : semantics% Work}
    (h : (semantics% tableValue) name contents success w = .ok (out, w')) :
    out = .stop (.returned (if success then .success (.table name contents)
      else .table name contents)) := by
  rw [(semantics_unfolded% tableValue)] at h
  obtain ⟨_, _, _, h⟩ := started h
  cases h
  rfl

theorem has_key (v : Assignment) (table : SymbolicTable) (key : Number) (i : Nat)
    (entry : SymbolicEntry) (here : (if i == 0 then table.first.key else table.second.key) = entry.key) :
    (table.hasKeyAt i key).eval v =
      (decide (i + 1 ≤ table.length.eval v) && decide (key.value v = entry.key.value v)) := by
  change ((table.active i).eval v &&
    (((key.le _).eval v) && ((Number.le _ key).eval v))) = _
  rw [here, Number.eval_le, Number.eval_le]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem entries_take (v : Assignment) (table : SymbolicTable) :
    tableEntries table v =
      [entryOf v table.first, entryOf v table.second].take (table.length.eval v) :=
  List.map_take ..

/-- The first argument of a list: it is translated, then the others after it. -/
theorem peel {depth : Nat} {ctx : semantics% Context} {a : K} {rest : List K}
    {seen : List Sym} {k : List Sym → StateT (semantics% Work) (Except String) Flow}
    {w w' : semantics% Work} {out : Flow}
    (h : (semantics% arguments) depth ctx (a :: rest) seen k w = .ok (out, w')) :
    ∃ below inner m m', depth = below + 1 ∧
      (semantics% evaluate) below ctx a w = .ok (inner, m) ∧
      (semantics% next) inner (fun x => (semantics% arguments) below ctx rest (x :: seen) k) m =
        .ok (out, m') := by
  cases depth with
  | zero => rw [(semantics_unfolded% arguments)] at h; cases h
  | succ below =>
    rw [(semantics_unfolded% arguments)] at h
    dsimp only at h
    obtain ⟨inner, m, ran, h⟩ := started h
    exact ⟨below, inner, m, w', rfl, ran, h⟩

theorem peeled {depth : Nat} {ctx : semantics% Context} {seen : List Sym}
    {k : List Sym → StateT (semantics% Work) (Except String) Flow}
    {w w' : semantics% Work} {out : Flow}
    (h : (semantics% arguments) depth ctx [] seen k w = .ok (out, w')) :
    k seen.reverse w = .ok (out, w') := by
  cases depth with
  | zero => rw [(semantics_unfolded% arguments)] at h; cases h
  | succ below =>
    rw [(semantics_unfolded% arguments)] at h
    exact h

theorem table_of {v : Assignment} {name payload : String} {capacity : Nat} {x : Sym}
    {value : Value} (h : Stands v (.table name capacity payload) x value) :
    ∃ contents : SymbolicTable, ∃ entries, x = .table name contents ∧
      value = .table name entries ∧ entries = tableEntries contents v ∧
      contents.length.eval v ≤ 2 ∧ TableEntry.valid capacity entries = true := by
  obtain ⟨stands, fits, short⟩ := h
  rcases fits with ⟨math, _⟩ | fits
  · cases math
  cases value with
  | table actual entries =>
    have matched : (name == actual && TableEntry.valid capacity entries) = true := fits
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    obtain ⟨rfl, valid⟩ := matched
    cases x <;> simp only [Denotes] at stands
    obtain ⟨rfl, same⟩ := stands
    exact ⟨_, _, rfl, rfl, same, by simpa only [Short] using short, valid⟩
  | _ => cases fits

theorem number_of {v : Assignment} {x : Sym} {value : Value}
    (h : Stands v .i32 x value) :
    ∃ n : Number, x = .num n ∧ value = .num (n.value v) ∧ fitsI32 (n.value v) = true := by
  obtain ⟨stands, fits, _⟩ := h
  rcases fits with ⟨math, _⟩ | fits
  · cases math
  cases value with
  | num k =>
    obtain ⟨n, rfl, rfl⟩ := num_of_flag stands
    exact ⟨n, rfl, rfl, fits⟩
  | _ => cases fits

theorem held_of {v : Assignment} {table : SymbolicTable} {capacity : Nat}
    (small : table.length.eval v ≤ 2)
    (valid : TableEntry.valid capacity (tableEntries table v) = true) :
    Held (tableEntries table v) :=
  held_valid valid (by rw [entries_take, List.length_take]; simp; omega)

theorem held_fits {entries : List TableEntry} (held : Held entries) :
    ∀ e ∈ entries, fitsI32 e.quantite = true ∧ fitsI32 e.titulaire = true := by
  intro e member
  cases held with
  | none => cases member
  | one a _ quantity holder =>
    rw [List.mem_singleton.mp member]
    exact ⟨quantity, holder⟩
  | two a b _ quantity holder _ quantity' holder' _ =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨quantity, holder⟩
    · rw [List.mem_singleton.mp member]
      exact ⟨quantity', holder'⟩

private theorem find_entries (v : Assignment) (table : SymbolicTable) (key : Number)
    (small : table.length.eval v ≤ 2) :
    (tableEntries table v).find? (·.key == key.value v) =
      if (table.hasKeyAt 0 key).eval v then some (entryOf v table.first)
      else if (table.hasKeyAt 1 key).eval v then some (entryOf v table.second) else none := by
  rw [entries_take, has_key v table key 0 table.first rfl, has_key v table key 1 table.second rfl]
  have here : ∀ e : SymbolicEntry,
      ((entryOf v e).key == key.value v) = decide (key.value v = e.key.value v) := by
    intro e
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact eq_comm
  generalize table.length.eval v = n at small ⊢
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
    simp [List.find?_cons, here] <;>
    by_cases a : key.value v = table.first.key.value v <;>
    by_cases b : key.value v = table.second.key.value v <;>
    simp [a, b] <;> simp [← b, a]

section Operations

variable {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
  {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token} {ty : Ty}
  {w w' : semantics% Work} {out : Flow}

theorem empty_sim (name : String) (typed : Typed s locals (.node t ty (.tableEmpty name) []))
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty (.tableEmpty name) []) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty (.tableEmpty name) [])) := by
  cases typed with
  | node shape _ =>
    obtain ⟨table, _, rfl, rfl⟩ := shape
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    have h := peeled h
    rw [(semantics_unfolded% tableOperation)] at h
    dsimp only at h
    rw [value_built h]
    simp only [evaluate.eq_def rt _ values (.node t table.ty (.tableEmpty table.name.text) [])]
    refine Sim.visit ⟨.table table.name.text [], Gives.pure _, ?_, .inr ?_, ?_⟩
    · simp only [TableDecl.ty]
      exact ⟨rfl, rfl⟩
    · show (table.name.text == table.name.text && TableEntry.valid table.capacity []) = true
      rw [beq_self_eq_true]
      simp [TableEntry.valid]
    · simp only [Bool.false_eq_true, ite_false, TableDecl.ty, Short]
      exact Nat.zero_le 2

theorem get_sim (ih : ∀ d ≤ depth, Simulates v rt s d) (table key : K)
    (declared : ∀ record layout reasons, ty = .outcome (.record record layout) reasons →
      layout = [("quantite", .i32), ("titulaire", .i32)])
    (typed : Typed s locals (.node t ty .tableGet [table, key]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .tableGet [table, key]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty .tableGet [table, key])) := by
  cases typed with
  | node shape children =>
    obtain ⟨name, capacity, payload, record, tableTy, _, keyTy, rfl⟩ := shape
    have one : Typed s locals table := children (table, 0) (by simp)
    have two : Typed s locals key := children (key, 1) (by simp)
    have layout := declared record.name.text _ ["Absent"] rfl
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨d1, first, m1, m2, rfl, ran, h⟩ := peel h
    have simA := ih d1 (by omega) _ _ _ _ _ _ _ one names constants translated evaluated ran
    rw [tableTy] at simA
    simp only [evaluate.eq_def rt _ values (.node t (.outcome record.ty ["Absent"]) .tableGet
      [table, key])]
    refine Sim.visit (Sim.seq simA (next_run v _ first _ _ _ h) fun x value n n' u xs done => ?_)
    obtain ⟨contents, entries, rfl, rfl, rfl, small, valid⟩ := table_of xs
    obtain ⟨d2, second, m3, m4, rfl, ran, done⟩ := peel done
    have simB := ih d2 (by omega) _ _ _ _ _ _ _ two names constants translated evaluated ran
    rw [keyTy] at simB
    refine Sim.seq simB (next_run v _ second _ _ _ done) fun y value k k' z ys last => ?_
    obtain ⟨number, rfl, rfl, _⟩ := number_of ys
    have last := peeled last
    rw [(semantics_unfolded% tableOperation)] at last
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at last
    dsimp only [RecordDecl.ty] at last
    obtain ⟨tail, _, built, last⟩ := started last
    rw [branch_built last, branch_built built]
    have gives := find_gives t (number.value v) (held_of small valid)
    have held := held_of small valid
    have stored : ∀ e : SymbolicEntry, entryOf v e ∈ tableEntries contents v →
        Stands v (.outcome record.ty ["Absent"])
          (.success (.record record.name.text
            [("quantite", .num e.quantite), ("titulaire", .num e.titulaire)]))
          (.success (.record record.name.text
            [("quantite", .num (e.quantite.value v)), ("titulaire", .num (e.titulaire.value v))])) := by
      intro e member
      obtain ⟨quantity, holder⟩ := held_fits held _ member
      refine ⟨?_, .inr ?_, ?_⟩
      · simp only [RecordDecl.ty, layout, Denotes, DenotesFields, and_self]
      · simp only [RecordDecl.ty, layout]
        change (record.name.text == record.name.text && (("quantite" == "quantite" &&
          fitsI32 (e.quantite.value v)) && (("titulaire" == "titulaire" &&
          fitsI32 (e.titulaire.value v)) && true))) = true
        rw [show fitsI32 (e.quantite.value v) = true from quantity,
          show fitsI32 (e.titulaire.value v) = true from holder]
        simp
      · simp [RecordDecl.ty, layout, Short, ShortFields]
    have absent : Stands v (.outcome record.ty ["Absent"]) (.failure 0) (.failure "Absent") := by
      refine ⟨by simp only [Denotes]; rfl, .inr rfl, ?_⟩
      simp only [Short]
      intro j below
      omega
    have picked := find_entries v contents number small
    dsimp only [RecordDecl.ty]
    cases first_ : (contents.hasKeyAt 0 number).eval v
    · cases second_ : (contents.hasKeyAt 1 number).eval v
      · rw [first_, second_] at picked
        simp only [Flow.run, first_, second_, Bool.false_eq_true, ite_false] at picked ⊢
        rw [picked] at gives
        exact ⟨.failure "Absent", gives.bind (Gives.pure _), absent⟩
      · rw [first_, second_] at picked
        simp only [Flow.run, first_, second_, Bool.false_eq_true, ite_false, ite_true] at picked ⊢
        rw [picked] at gives
        refine ⟨_, gives.bind (Gives.pure _), stored contents.second ?_⟩
        exact List.mem_of_find?_eq_some picked
    · rw [first_] at picked
      simp only [Flow.run, first_, ite_true] at picked ⊢
      rw [picked] at gives
      refine ⟨_, gives.bind (Gives.pure _), stored contents.first ?_⟩
      exact List.mem_of_find?_eq_some picked

end Operations

end Pendula.Proof
