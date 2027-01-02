import Pendula.TranslationTables

/-!
The induction (`Simulates`) over the two table operations that build a new table from an old one:
`tableInsert` and `tableRemove`, on tables of two entries.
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

/-! ### What the evaluator does -/

private theorem remove_gives (t : Token) (key : Int) {entries : List TableEntry}
    (held : Held entries) :
    Gives (fun _ => removeEntry t key entries)
      (match (generalizing := false) entries with
        | [a] => if a.key = key then some [] else none
        | [a, b] => if a.key = key then some [b] else if b.key = key then some [a] else none
        | _ => none) := by
  have nil : Gives (fun _ => removeEntry t key []) none := by
    simp only [removeEntry]
    exact Gives.pure _
  have step : ∀ (e : TableEntry) (rest : List TableEntry) (found : Option (List TableEntry)),
      Gives (fun _ => removeEntry t key rest) found →
      Gives (fun _ => removeEntry t key (e :: rest))
        (if e.key = key then some rest else if e.key > key then none else found.map (e :: ·)) := by
    intro e rest found next
    simp only [removeEntry]
    refine (visit_gives t 1).bind ?_
    by_cases same : e.key = key
    · simp only [same, beq_self_eq_true, ite_true]
      exact Gives.pure _
    · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, same]
      by_cases above : e.key > key
      · simp only [above, ite_true]
        exact Gives.pure _
      · simp only [above, ite_false]
        refine next.bind ?_
        cases found with
        | none => exact Gives.pure _
        | some reduced =>
          exact (visit_gives t 1).bind (Gives.pure _)
  cases held with
  | none => exact nil
  | one a =>
    have done := step a [] none nil
    simp only [Option.map_none, ite_self] at done
    exact done
  | two a b _ _ _ _ _ _ sorted =>
    have done := step a [b] _ (step b [] none nil)
    simp only [Option.map_none, ite_self] at done
    have same : (if a.key = key then some [b] else if b.key = key then some [a] else none) =
        if a.key = key then some [b] else if a.key > key then none
        else (if b.key = key then some [] else none).map (a :: ·) := by
      by_cases first : a.key = key
      · simp [first]
      · by_cases second : b.key = key
        · have : ¬ a.key > key := by omega
          simp [first, second, this]
        · simp [first, second]
    dsimp only
    rw [same]
    exact done

/-- What `insertEntry` answers on a table that holds at most two entries. -/
private def inserted (e : TableEntry) : List TableEntry → Except String (List TableEntry)
  | [] => .ok [e]
  | [a] => if e.key = a.key then .error "Doublon"
      else if a.key < e.key then .ok [a, e] else .ok [e, a]
  | a :: b :: _ => if e.key = a.key ∨ e.key = b.key then .error "Doublon" else .error "Pleine"

set_option linter.unusedSimpArgs false in
private theorem insert_gives (t : Token) (e : TableEntry) {entries : List TableEntry}
    (held : Held entries) :
    Gives (fun _ => insertEntry t e 2 entries) (inserted e entries) := by
  cases held with
  | none =>
    simp only [insertEntry, List.forIn_nil, pure_bind, inserted]
    exact (visit_gives t _).bind (Gives.pure _)
  | one a =>
    simp only [insertEntry, List.forIn_cons, List.forIn_nil, inserted]
    by_cases first : e.key = a.key
    · simp only [first, beq_self_eq_true, ite_true, bind_assoc, pure_bind]
      exact (visit_gives t 1).bind (Gives.pure _)
    · by_cases less : a.key < e.key <;>
        simp only [beq_eq_false_iff_ne.mpr first, Bool.false_eq_true, ite_false, first, less,
          ite_true, bind_assoc, pure_bind, ge_iff_le, Nat.reduceAdd, Nat.reduceLeDiff] <;>
        exact (visit_gives t 1).bind ((visit_gives t _).bind (Gives.pure _))
  | two a b =>
    simp only [insertEntry, List.forIn_cons, List.forIn_nil, inserted]
    by_cases first : e.key = a.key
    · simp only [first, beq_self_eq_true, ite_true, true_or, bind_assoc, pure_bind]
      exact (visit_gives t 1).bind (Gives.pure _)
    · by_cases second : e.key = b.key
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr second))]
        by_cases less : a.key < e.key <;>
          simp only [beq_eq_false_iff_ne.mpr first, Bool.false_eq_true, ite_false, less, ite_true,
            second, beq_self_eq_true, bind_assoc, pure_bind] <;>
          simp only [← second, beq_eq_false_iff_ne.mpr first, Bool.false_eq_true, ite_false, less,
            ite_true, beq_self_eq_true, bind_assoc, pure_bind] <;>
          exact (visit_gives t 1).bind ((visit_gives t 1).bind (Gives.pure _))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨first, second⟩))]
        by_cases one : a.key < e.key <;> by_cases other : b.key < e.key <;>
          simp only [beq_eq_false_iff_ne.mpr first, beq_eq_false_iff_ne.mpr second,
            Bool.false_eq_true, ite_false, one, other, ite_true, bind_assoc, pure_bind,
            ge_iff_le, Nat.reduceAdd, Nat.reduceLeDiff, Nat.le_refl] <;>
          exact (visit_gives t 1).bind ((visit_gives t 1).bind (Gives.pure _))

/-! ### What the model's conditions say -/

private theorem active_eval (v : Assignment) (table : SymbolicTable) (i : Nat) :
    (table.active i).eval v = decide (i + 1 ≤ table.length.eval v) := rfl

private theorem either_eval (v : Assignment) (a b : Formula) :
    (Formula.either a b).eval v = (a.eval v || b.eval v) := rfl

private theorem valid_nil : TableEntry.valid 2 [] = true := by
  simp [TableEntry.valid]

private theorem valid_one {a : TableEntry} (held : Held [a]) : TableEntry.valid 2 [a] = true := by
  cases held with
  | one _ key quantity holder => simp [TableEntry.valid, key, quantity, holder]

private theorem valid_two {a b : TableEntry} (held : Held [a, b]) :
    TableEntry.valid 2 [a, b] = true := by
  cases held with
  | two _ _ key quantity holder key' quantity' holder' sorted =>
    simp [TableEntry.valid, key, quantity, holder, key', quantity', holder', sorted]

private theorem stored (v : Assignment) {name payload : String} {reasons : List String}
    (contents : SymbolicTable) {entries : List TableEntry}
    (same : entries = tableEntries contents v) (small : contents.length.eval v ≤ 2)
    (valid : TableEntry.valid 2 entries = true) :
    Stands v (.outcome (.table name 2 payload) reasons) (.success (.table name contents))
      (.success (.table name entries)) := by
  refine ⟨?_, .inr ?_, ?_⟩
  · simp only [Denotes]
    exact ⟨trivial, same⟩
  · show (name == name && TableEntry.valid 2 entries) = true
    rw [beq_self_eq_true, valid]
    rfl
  · simp only [Short]
    exact small

private theorem refused (v : Assignment) (payload : Ty) (reasons : List String) (index : Nat)
    (reason : String) (here : reasons[index]? = some reason)
    (first : ∀ j < index, reasons[j]? ≠ reasons[index]?) :
    Stands v (.outcome payload reasons) (.failure index) (.failure reason) := by
  refine ⟨?_, .inr ?_, ?_⟩
  · simp only [Denotes]
    exact here
  · show reasons.contains reason = true
    exact List.contains_iff_mem.mpr (List.mem_of_getElem? here)
  · simp only [Short]
    exact first

section Updates

variable {v : Assignment} {rt : Runtime} {s : Signature} {depth : Nat}
  {ctx : semantics% Context} {locals : List (String × Ty)} {values : Values} {t : Token} {ty : Ty}
  {w w' : semantics% Work} {out : Flow}

theorem insert_sim (ih : ∀ d ≤ depth, Simulates v rt s d) (table key quantity holder : K)
    (declared : ∀ name capacity payload, table.ty = .table name capacity payload → capacity = 2)
    (typed : Typed s locals (.node t ty .tableInsert [table, key, quantity, holder]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx
      (.node t ty .tableInsert [table, key, quantity, holder]) w = .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty .tableInsert [table, key, quantity, holder])) := by
  cases typed with
  | node shape children =>
    obtain ⟨⟨name, capacity, payload, tableTy⟩, keyTy, quantityTy, holderTy, rfl⟩ := shape
    have one : Typed s locals table := children (table, 0) (by simp)
    have two : Typed s locals key := children (key, 1) (by simp)
    have three : Typed s locals quantity := children (quantity, 2) (by simp)
    have four : Typed s locals holder := children (holder, 3) (by simp)
    obtain rfl := declared _ _ _ tableTy
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨d1, first, m1, m2, rfl, ran, h⟩ := peel h
    have simA := ih d1 (by omega) _ _ _ _ _ _ _ one names constants translated evaluated ran
    rw [tableTy] at simA
    simp only [evaluate.eq_def rt _ values (.node t (.outcome table.ty ["Doublon", "Pleine"])
      .tableInsert [table, key, quantity, holder])]
    refine Sim.visit (Sim.seq simA (next_run v _ first _ _ _ h) fun x value n n' u xs done => ?_)
    obtain ⟨contents, entries, rfl, rfl, rfl, small, valid⟩ := table_of xs
    obtain ⟨d2, second, m3, m4, rfl, ran, done⟩ := peel done
    have simB := ih d2 (by omega) _ _ _ _ _ _ _ two names constants translated evaluated ran
    rw [keyTy] at simB
    refine Sim.seq simB (next_run v _ second _ _ _ done) fun y value k k' z ys done => ?_
    obtain ⟨number, rfl, rfl, keyFits⟩ := number_of ys
    obtain ⟨d3, third, m5, m6, rfl, ran, done⟩ := peel done
    have simC := ih d3 (by omega) _ _ _ _ _ _ _ three names constants translated evaluated ran
    rw [quantityTy] at simC
    refine Sim.seq simC (next_run v _ third _ _ _ done) fun q value p p' z' qs done => ?_
    obtain ⟨amount, rfl, rfl, amountFits⟩ := number_of qs
    obtain ⟨d4, fourth, m7, m8, rfl, ran, done⟩ := peel done
    have simD := ih d4 (by omega) _ _ _ _ _ _ _ four names constants translated evaluated ran
    rw [holderTy] at simD
    refine Sim.seq simD (next_run v _ fourth _ _ _ done) fun r value c c' z'' rs last => ?_
    obtain ⟨owner, rfl, rfl, ownerFits⟩ := number_of rs
    have last := peeled last
    rw [(semantics_unfolded% tableOperation)] at last
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at last
    obtain ⟨left, _, builtLeft, last⟩ := started last
    obtain ⟨right, _, builtRight, last⟩ := started last
    obtain ⟨single, _, builtSingle, last⟩ := started last
    obtain ⟨sorted, _, builtSorted, last⟩ := started last
    obtain ⟨fresh, _, builtFresh, last⟩ := started last
    obtain ⟨room, _, builtRoom, last⟩ := started last
    rw [branch_built last, branch_built builtRoom, branch_built builtFresh,
      branch_built builtSorted, value_built builtLeft, value_built builtRight,
      value_built builtSingle]
    have held := held_of small valid
    have gives := insert_gives t
      ⟨number.value v, amount.value v, owner.value v⟩ held
    rw [tableTy]
    have duplicate := refused v (.table name 2 payload) ["Doublon", "Pleine"] 0 "Doublon" rfl
      (fun j below => by omega)
    have full := refused v (.table name 2 payload) ["Doublon", "Pleine"] 1 "Pleine" rfl
      (fun j below => by
        have : j = 0 := by omega
        subst this
        decide)
    simp only [Flow.run, either_eval, active_eval, Number.eval_le,
      has_key v contents number 0 contents.first rfl,
      has_key v contents number 1 contents.second rfl]
    have listed := entries_take v contents
    rcases (by omega : contents.length.eval v = 0 ∨ contents.length.eval v = 1 ∨
        contents.length.eval v = 2) with size | size | size <;>
      rw [size] at listed <;>
      simp only [List.take_zero, List.take_succ_cons] at listed <;>
      rw [listed] at gives held ⊢ <;>
      simp only [size, inserted] at gives ⊢
    · simp (config := { decide := true }) only [ite_false]
      refine ⟨_, gives.bind (Gives.pure _), stored v (.singleton ⟨number, amount, owner⟩) rfl
        (by change 1 ≤ 2; omega) (valid_one (.one _ keyFits amountFits ownerFits))⟩
    · obtain ⟨_, firstKey, firstAmount, firstOwner⟩ : True ∧
          fitsI32 (contents.first.key.value v) = true ∧
          fitsI32 (contents.first.quantite.value v) = true ∧
          fitsI32 (contents.first.titulaire.value v) = true := by
        cases held with
        | one _ key quantity holder => exact ⟨trivial, key, quantity, holder⟩
      by_cases dup : number.value v = contents.first.key.value v
      · simp only [entryOf, dup, ite_true] at gives
        simp [dup]
        exact ⟨_, gives.bind (Gives.pure _), duplicate⟩
      · by_cases less : contents.first.key.value v < number.value v
        · have after : ¬ number.value v ≤ contents.first.key.value v := by omega
          simp only [entryOf, dup, less, ite_false, ite_true] at gives
          simp [dup, after]
          exact ⟨_, gives.bind (Gives.pure _), stored v
            (.pair contents.first ⟨number, amount, owner⟩) rfl (by change 2 ≤ 2; omega)
            (valid_two (.two _ _ firstKey firstAmount firstOwner keyFits amountFits ownerFits less))⟩
        · have before : number.value v ≤ contents.first.key.value v := by omega
          have strict : number.value v < contents.first.key.value v := by omega
          simp only [entryOf, dup, less, ite_false] at gives
          simp [dup, before]
          exact ⟨_, gives.bind (Gives.pure _), stored v
            (.pair ⟨number, amount, owner⟩ contents.first) rfl (by change 2 ≤ 2; omega)
            (valid_two (.two _ _ keyFits amountFits ownerFits firstKey firstAmount firstOwner strict))⟩
    · by_cases dup : number.value v = contents.first.key.value v ∨
          number.value v = contents.second.key.value v
      · simp only [entryOf, dup, ite_true] at gives
        simp [dup]
        exact ⟨_, gives.bind (Gives.pure _), duplicate⟩
      · simp only [entryOf, dup, ite_false] at gives
        obtain ⟨one, two⟩ := not_or.mp dup
        simp [one, two]
        exact ⟨_, gives.bind (Gives.pure _), full⟩

theorem remove_sim (ih : ∀ d ≤ depth, Simulates v rt s d) (table key : K)
    (declared : ∀ name capacity payload, table.ty = .table name capacity payload → capacity = 2)
    (typed : Typed s locals (.node t ty .tableRemove [table, key]))
    (names : Env v locals ((semantics% Context.locals) ctx) values)
    (constants : Constants v s.program ((semantics% Context.constants) ctx) rt.constants)
    (translated : Linked s.program ((semantics% Context.program) ctx))
    (evaluated : Linked s.program rt.program)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .tableRemove [table, key]) w =
      .ok (out, w')) :
    Sim v s.calls ty (out.run v)
      (fun d => evaluate rt d values (.node t ty .tableRemove [table, key])) := by
  cases typed with
  | node shape children =>
    obtain ⟨⟨name, capacity, payload, tableTy⟩, keyTy, rfl⟩ := shape
    have one : Typed s locals table := children (table, 0) (by simp)
    have two : Typed s locals key := children (key, 1) (by simp)
    obtain rfl := declared _ _ _ tableTy
    rw [(semantics_unfolded% evaluate)] at h
    dsimp only at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨d1, first, m1, m2, rfl, ran, h⟩ := peel h
    have simA := ih d1 (by omega) _ _ _ _ _ _ _ one names constants translated evaluated ran
    rw [tableTy] at simA
    simp only [evaluate.eq_def rt _ values (.node t (.outcome table.ty ["Absent"])
      .tableRemove [table, key])]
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
    obtain ⟨rest, _, builtRest, last⟩ := started last
    obtain ⟨head, _, builtHead, last⟩ := started last
    obtain ⟨none_, _, builtNone, last⟩ := started last
    obtain ⟨afterFirst, _, builtFirst, last⟩ := started last
    obtain ⟨afterSecond, _, builtSecond, last⟩ := started last
    rw [branch_built last, branch_built builtFirst, branch_built builtSecond,
      value_built builtRest, value_built builtHead, value_built builtNone]
    have held := held_of small valid
    have gives := remove_gives t (number.value v) held
    have absent := refused v (.table name 2 payload) ["Absent"] 0 "Absent" rfl
      (fun j below => by omega)
    rw [tableTy]
    simp only [Flow.run, active_eval,
      has_key v contents number 0 contents.first rfl,
      has_key v contents number 1 contents.second rfl]
    have listed := entries_take v contents
    rcases (by omega : contents.length.eval v = 0 ∨ contents.length.eval v = 1 ∨
        contents.length.eval v = 2) with size | size | size <;>
      rw [size] at listed <;>
      simp only [List.take_zero, List.take_succ_cons] at listed <;>
      rw [listed] at gives held ⊢ <;>
      simp only [size] at gives ⊢
    · simp (config := { decide := true }) only [ite_false]
      refine ⟨_, gives.bind ?_, absent⟩
      exact Gives.pure _
    · by_cases same : contents.first.key.value v = number.value v
      · rw [ite_eq_left (show (entryOf v contents.first).key = number.value v from same)] at gives
        simp [same]
        refine ⟨_, gives.bind ?_,
          stored v .empty rfl (by change 0 ≤ 2; omega) valid_nil⟩
        exact Gives.pure _
      · have other : ¬ number.value v = contents.first.key.value v := Ne.symm same
        rw [ite_eq_right (show ¬ (entryOf v contents.first).key = number.value v from same)] at gives
        simp [other]
        refine ⟨_, gives.bind ?_, absent⟩
        exact Gives.pure _
    · obtain ⟨firstFits, secondFits⟩ :
          (fitsI32 (contents.first.key.value v) = true ∧
            fitsI32 (contents.first.quantite.value v) = true ∧
            fitsI32 (contents.first.titulaire.value v) = true) ∧
          (fitsI32 (contents.second.key.value v) = true ∧
            fitsI32 (contents.second.quantite.value v) = true ∧
            fitsI32 (contents.second.titulaire.value v) = true) := by
        cases held with
        | two _ _ key quantity holder key' quantity' holder' _ =>
          exact ⟨⟨key, quantity, holder⟩, key', quantity', holder'⟩
      by_cases same : contents.first.key.value v = number.value v
      · rw [ite_eq_left (show (entryOf v contents.first).key = number.value v from same)] at gives
        simp [same]
        refine ⟨_, gives.bind ?_, stored v (.singleton contents.second) rfl
          (by change 1 ≤ 2; omega)
          (valid_one (.one _ secondFits.1 secondFits.2.1 secondFits.2.2))⟩
        exact Gives.pure _
      · have other : ¬ number.value v = contents.first.key.value v := Ne.symm same
        by_cases last_ : contents.second.key.value v = number.value v
        · rw [ite_eq_right (show ¬ (entryOf v contents.first).key = number.value v from same),
            ite_eq_left (show (entryOf v contents.second).key = number.value v from last_)] at gives
          simp [other, last_]
          refine ⟨_, gives.bind ?_, stored v (.singleton contents.first) rfl
            (by change 1 ≤ 2; omega)
            (valid_one (.one _ firstFits.1 firstFits.2.1 firstFits.2.2))⟩
          exact Gives.pure _
        · have other' : ¬ number.value v = contents.second.key.value v := Ne.symm last_
          rw [ite_eq_right (show ¬ (entryOf v contents.first).key = number.value v from same),
            ite_eq_right (show ¬ (entryOf v contents.second).key = number.value v from last_)] at gives
          simp [other, other']
          refine ⟨_, gives.bind ?_, absent⟩
          exact Gives.pure _

end Updates

end Pendula.Proof
