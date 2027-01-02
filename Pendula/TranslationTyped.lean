import Pendula.Equality
import Pendula.TranslationDomain

/-!
What the reader guarantees about the types of a tree that it accepts (issue #170): the
induction on the program uses these facts, and nothing else of the reader.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "reader_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId))

local elab "reader_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

deriving instance ReflBEq, LawfulBEq for Token

private instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq _ _
  rfl := Ty.beq_refl _

/-- What a tree is read against. -/
structure Signature where
  program : Program -- the functions and constants declared before
  records : List RecordDecl
  tables : List TableDecl
  output : Ty
  calls : Bool -- not in a clause

mutual
/-- What the reader guarantees of every type: no record holds a mathematical integer or repeats a
name, and a table holds at most two entries of quantity and holder. -/
def Fine (records : List RecordDecl) : Ty → Prop
  | .record _ fields => (fields.map (·.1)).Nodup ∧ FineFields records fields
  | .table _ capacity payload => capacity = 2 ∧
      ∃ record, records.find? (·.name.text == payload) = some record ∧
        record.fields.map (fun (t, ty) => (t.text, ty)) = [("quantite", .i32), ("titulaire", .i32)]
  | .outcome payload _ => payload ≠ .math ∧ Fine records payload
  | _ => True

def FineFields (records : List RecordDecl) : List (String × Ty) → Prop
  | [] => True
  | (_, ty) :: rest => ty ≠ .math ∧ Fine records ty ∧ FineFields records rest
end

/-- The declarations that a tree is read against have fine types. -/
structure Facts (s : Signature) : Prop where
  records : ∀ r ∈ s.records, Fine s.records r.ty
  tables : ∀ t ∈ s.tables, Fine s.records t.ty
  program : ∀ d ∈ s.program, Fine s.records d.output
  output : Fine s.records s.output

/-- Every name of `locals` has a fine type. -/
def FineLocals (records : List RecordDecl) (locals : List (String × Ty)) : Prop :=
  ∀ name ty, locals.lookup name = some ty → Fine records ty

/-- What the type of a node says of the types of its children, operation by operation. -/
def Shape (s : Signature) (locals : List (String × Ty)) (ty : Ty) (op : Op) (args : List K) :
    Prop :=
  match op, args with
  | .number n, [] => fitsI32 n = true ∧ ty = .i32
  | .boolean _, [] => ty = .bool
  | .ref x, [] => locals.lookup x = some ty ∨ (locals.lookup x = none ∧
      ∃ d, s.program.find? (·.name.text == x) = some d ∧ d.constant = true ∧ d.output = ty)
  | .call x, args => ∃ d, s.program.find? (·.name.text == x) = some d ∧ s.calls = true ∧
      d.constant = false ∧ d.output = ty ∧ args.map Tree.ty = d.params.map (·.2)
  | .record x labels, args => ∃ layout, ty = .record x layout ∧
      (∃ record ∈ s.records, record.ty = ty) ∧ labels.length = args.length ∧
      labels.length = layout.length ∧
      ∀ p ∈ labels.zip (args.map Tree.ty), layout.lookup p.1.text = some p.2
  | .field x, [a] => ∃ name layout, a.ty = .record name layout ∧ layout.lookup x = some ty
  | .tableEmpty x, [] => ∃ table ∈ s.tables, table.name.text = x ∧ ty = table.ty
  | .tableGet, [table, key] => ∃ name capacity payload record,
      table.ty = .table name capacity payload ∧ s.records.find? (·.name.text == payload) = some record ∧ key.ty = .i32 ∧
        ty = .outcome record.ty ["Absent"]
  | .tableInsert, [table, key, quantity, holder] => (∃ name capacity payload,
      table.ty = .table name capacity payload) ∧ key.ty = .i32 ∧ quantity.ty = .i32 ∧
        holder.ty = .i32 ∧ ty = .outcome table.ty ["Doublon", "Pleine"]
  | .tableRemove, [table, key] => (∃ name capacity payload,
      table.ty = .table name capacity payload) ∧ key.ty = .i32 ∧
        ty = .outcome table.ty ["Absent"]
  | .binary symbol, [x, y] => x.ty = y.ty ∧
      ((symbol ∈ ["+", "-"] ∧ (x.ty = .i32 ∨ x.ty = .math) ∧ ty = x.ty) ∨
       (symbol ∈ ["<", ">", "<=", ">="] ∧ (x.ty = .i32 ∨ x.ty = .math) ∧ ty = .bool) ∨
       (symbol ∈ ["=", "!="] ∧ ty = .bool) ∨
       (symbol ∈ ["and", "or", "implies"] ∧ x.ty = .bool ∧ ty = .bool))
  | .negate, [x] => x.ty = .bool ∧ ty = .bool
  | .widen, [x] => x.ty = .i32 ∧ ty = .math
  | .branch, [guard, yes, no] => guard.ty = .bool ∧ yes.ty = ty ∧ no.ty = ty
  | .success, [x] => ∃ payload errors, ty = .outcome payload errors ∧ ty = s.output ∧
      x.ty = payload
  | .failure reason, [] => ∃ payload errors, ty = .outcome payload errors ∧ ty = s.output ∧
      reason ∈ errors
  | .bind _, [_, body] => body.ty = ty
  | .cases _ errors, subject :: ok :: branches => ∃ payload reasons,
      subject.ty = .outcome payload reasons ∧ branches.length = errors.length ∧
        errors.mergeSort = reasons.mergeSort ∧ ok.ty = ty ∧ ∀ b ∈ branches, b.ty = ty
  | _, _ => False

/-- The names that the child at `index` is read with. -/
def childLocals (locals : List (String × Ty)) (op : Op) (args : List K) (index : Nat) :
    List (String × Ty) :=
  match op, args.map Tree.ty, index with
  | .bind name, ty :: _, 1 => (name, ty) :: locals
  | .cases name _, .outcome ty _ :: _, 1 => (name, ty) :: locals
  | _, _, _ => locals

inductive Typed (s : Signature) : List (String × Ty) → K → Prop
  | node {locals : List (String × Ty)} {token : Token} {ty : Ty} {op : Op} {args : List K} :
      Shape s locals ty op args → Fine s.records ty →
      (∀ p ∈ args.zipIdx, Typed s (childLocals locals op args p.2) p.1) →
      Typed s locals (.node token ty op args)

/-! ### The types of a node -/

private theorem fine_field {records : List RecordDecl} {fields : List (String × Ty)}
    (fine : FineFields records fields) {name : String} {ty : Ty}
    (found : fields.lookup name = some ty) : Fine records ty := by
  induction fields with
  | nil => cases found
  | cons first rest ih =>
    obtain ⟨key, type⟩ := first
    simp only [FineFields] at fine
    rw [List.lookup_cons] at found
    cases same : name == key <;> rw [same] at found
    · exact ih fine.2.2 found
    · cases found
      exact fine.2.1

/-- The type of a node is fine when the names it reads and the types of its children are. -/
theorem fine_of_shape {s : Signature} {locals : List (String × Ty)} {ty : Ty} {op : Op}
    {args : List K} (facts : Facts s) (names : FineLocals s.records locals)
    (shape : Shape s locals ty op args) (children : ∀ a ∈ args, Fine s.records a.ty) :
    Fine s.records ty := by
  unfold Shape at shape
  split at shape
  · obtain ⟨_, rfl⟩ := shape
    trivial
  · subst shape
    trivial
  · rcases shape with local_ | ⟨_, d, found, _, rfl⟩
    · exact names _ _ local_
    · exact facts.program d (List.mem_of_find?_eq_some found)
  · obtain ⟨d, found, _, _, rfl, _⟩ := shape
    exact facts.program d (List.mem_of_find?_eq_some found)
  · obtain ⟨_, _, ⟨record, member, rfl⟩, _⟩ := shape
    exact facts.records record member
  · obtain ⟨_, _, subject, found⟩ := shape
    have fine := children _ (List.mem_cons_self ..)
    rw [subject] at fine
    simp only [Fine] at fine
    exact fine_field fine.2 found
  · obtain ⟨table, member, _, rfl⟩ := shape
    exact facts.tables table member
  · obtain ⟨_, _, _, record, _, found, _, rfl⟩ := shape
    have fine := facts.records record (List.mem_of_find?_eq_some found)
    refine ⟨?_, fine⟩
    unfold RecordDecl.ty
    intro h
    cases h
  · obtain ⟨⟨_, _, _, table⟩, _, _, _, rfl⟩ := shape
    have fine := children _ (List.mem_cons_self ..)
    refine ⟨?_, fine⟩
    rw [table]
    intro h
    cases h
  · obtain ⟨⟨_, _, _, table⟩, _, rfl⟩ := shape
    have fine := children _ (List.mem_cons_self ..)
    refine ⟨?_, fine⟩
    rw [table]
    intro h
    cases h
  · obtain ⟨_, known⟩ := shape
    rcases known with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact children _ (List.mem_cons_self ..)
    all_goals trivial
  · obtain ⟨_, rfl⟩ := shape
    trivial
  · obtain ⟨_, rfl⟩ := shape
    trivial
  · obtain ⟨_, yes, _⟩ := shape
    rw [← yes]
    exact children _ (by simp)
  · obtain ⟨_, _, _, output, _⟩ := shape
    rw [output]
    exact facts.output
  · obtain ⟨_, _, _, output, _⟩ := shape
    rw [output]
    exact facts.output
  · rw [← shape]
    exact children _ (by simp)
  · obtain ⟨_, _, _, _, _, same, _⟩ := shape
    rw [← same]
    exact children _ (by simp)
  · exact shape.elim

/-! ### The reader accepts only typed trees -/

private theorem done_of_bind {α β : Type} {a : Except String α} {f : α → Except String β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem ensured {t : Token} {ok : Bool} {u : Unit}
    (h : (reader_private% ensureAt) t ok = .ok u) : ok = true := by
  rw [reader_unfolded% ensureAt] at h
  cases ok
  · cases h
  · rfl

/-- No local has the name of an earlier declaration. -/
private def Apart (s : reader_private% Scope) : Prop :=
  ∀ d ∈ (reader_private% Scope.previous) s, ((reader_private% Scope.locals) s).lookup d.name.text = none

private def signature (s : reader_private% Scope) : Signature :=
  ⟨(reader_private% Scope.previous) s, (reader_private% Scope.records) s,
    (reader_private% Scope.tables) s, (reader_private% Scope.output) s,
    (reader_private% Scope.calls) s⟩

private theorem extended (s s' : reader_private% Scope) (id : Token) (ty : Ty)
    (h : (reader_private% extend) s id ty = .ok s') (apart : Apart s) :
    Apart s' ∧ signature s' = signature s ∧
      (reader_private% Scope.locals) s' = (id.text, ty) :: (reader_private% Scope.locals) s := by
  rw [reader_unfolded% extend] at h
  obtain ⟨_, checked, h⟩ := done_of_bind h
  cases h
  have ok := ensured checked
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  have unused : ((reader_private% Scope.previous) s).any (·.name.text == id.text) = false :=
    ok.1.1.1.1.1.1
  refine ⟨fun d member => ?_, rfl, rfl⟩
  have other : (d.name.text == id.text) = false := by
    simpa using List.any_eq_false.mp unused d member
  change List.lookup d.name.text ((id.text, ty) :: _) = none
  rw [List.lookup_cons, other]
  exact apart d member

private theorem each {α : Type} (l : List α)
    (f : (a : α) → a ∈ l → PUnit → Except String (ForInStep PUnit))
    (u : PUnit) (h : forIn' l () f = .ok u) (yields : ∀ a m r, f a m () = .ok r → r = .yield ()) :
    ∀ a (m : a ∈ l), f a m () = .ok (.yield ()) := by
  induction l with
  | nil => intro a m; cases m
  | cons x rest more =>
    rw [List.forIn'_cons] at h
    obtain ⟨r, first, h⟩ := done_of_bind h
    have := yields _ _ _ first
    subst this
    intro a m
    rcases List.mem_cons.mp m with rfl | m'
    · exact first
    · exact more (fun a m => f a (List.mem_cons_of_mem _ m))
        h (fun a m => yields a (List.mem_cons_of_mem _ m)) a m'

private theorem paired (raws : List Raw) (args : List K) (size : raws.length = args.length)
    (p : K × Nat) (m : p ∈ args.zipIdx) : ∃ raw, ((raw, p.1), p.2) ∈ (raws.zip args).zipIdx := by
  obtain ⟨a, i⟩ := p
  rw [List.mem_zipIdx_iff_getElem?] at m
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp m
  refine ⟨raws[i]'(by omega), ?_⟩
  rw [List.mem_zipIdx_iff_getElem?]
  rw [List.getElem?_eq_some_iff]
  exact ⟨by simp; omega, by rw [List.getElem_zip]; exact Prod.ext rfl same⟩

/-- The loop over the children, which the reader runs after the checks of the node. -/
private theorem children_typed (s : reader_private% Scope) (t : Token) (op : Op) (raws : List Raw)
    (args : List K) (u : Unit) (size : raws.length = args.length) (apart : Apart s)
    (bound : ∀ name, op = .bind name → name = t.text)
    (chosen : ∀ name errors, op = .cases name errors → name = t.text)
    (facts : Facts (signature s))
    (names : FineLocals ((reader_private% Scope.records) s) ((reader_private% Scope.locals) s))
    (ih : ∀ a ∈ args, ∀ raw (scope : reader_private% Scope) (u : Unit),
      (reader_private% term) scope raw a = .ok u → Apart scope → Facts (signature scope) →
        FineLocals ((reader_private% Scope.records) scope) ((reader_private% Scope.locals) scope) →
        Typed (signature scope) ((reader_private% Scope.locals) scope) a)
    (h : (do
      for _step : pair in (raws.zip args).zipIdx do
        let scope ← match op, args.map Tree.ty, pair.2 with
          | .bind _, a :: _, 1 | .cases .., .outcome a _ :: _, 1 => (reader_private% extend) s t a
          | _, _, _ => pure s
        (reader_private% term) scope pair.1.1 pair.1.2
      : Except String Unit) = .ok u) :
    ∀ p ∈ args.zipIdx,
      Typed (signature s) (childLocals ((reader_private% Scope.locals) s) op args p.2) p.1 := by
  -- The second child of `let` and of `case` is read with a name of the type of the first.
  suffices main : ∀ p ∈ args.zipIdx,
      (p.2 = 1 → ∀ a rest, args = a :: rest → Fine ((reader_private% Scope.records) s) a.ty) →
      Typed (signature s) (childLocals ((reader_private% Scope.locals) s) op args p.2) p.1 by
    refine fun p member => main p member fun _ a rest same => ?_
    have first : (a, 0) ∈ args.zipIdx := by
      rw [same, List.zipIdx_cons]
      exact List.mem_cons_self ..
    cases main (a, 0) first (fun h => by cases h) with
    | node _ fine _ => exact fine
  intro p member earlier
  have more : ∀ ty, Fine ((reader_private% Scope.records) s) ty → ∀ name,
      FineLocals ((reader_private% Scope.records) s)
        ((name, ty) :: (reader_private% Scope.locals) s) := fun ty fine name other found h => by
    rw [List.lookup_cons] at h
    cases same : other == name <;> rw [same] at h
    · exact names _ _ h
    · cases h
      exact fine
  obtain ⟨raw, at_⟩ := paired raws args size p member
  have inArgs : p.1 ∈ args := by
    obtain ⟨a, i⟩ := p
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  obtain ⟨_, loop, _⟩ := done_of_bind h
  have body := each _ _ _ loop (fun a m r done => by
    split at done
    all_goals
      obtain ⟨_, _, done⟩ := done_of_bind done
      obtain ⟨_, _, done⟩ := done_of_bind done
      cases done
      rfl) _ at_
  unfold childLocals
  split at body
  · rename_i name a tail types index
    obtain ⟨scope, made, body⟩ := done_of_bind body
    obtain ⟨_, ran, _⟩ := done_of_bind body
    obtain ⟨apart', same, locals⟩ := extended s scope t a made apart
    have records : (reader_private% Scope.records) scope = (reader_private% Scope.records) s :=
      congrArg Signature.records same
    obtain ⟨first, others, shape, typeOf, _⟩ := List.map_eq_cons_iff.mp types
    have fine := earlier index first others shape
    rw [typeOf] at fine
    have this := ih p.1 inArgs _ _ _ ran apart' (same ▸ facts)
      (by rw [records, locals]; exact more _ fine _)
    rw [same, locals, ← bound name rfl] at this
    simp only [types, show p.2 = 1 from index]
    exact this
  · rename_i name errors a reasons tail types index
    obtain ⟨scope, made, body⟩ := done_of_bind body
    obtain ⟨_, ran, _⟩ := done_of_bind body
    obtain ⟨apart', same, locals⟩ := extended s scope t a made apart
    have records : (reader_private% Scope.records) scope = (reader_private% Scope.records) s :=
      congrArg Signature.records same
    obtain ⟨first, others, shape, typeOf, _⟩ := List.map_eq_cons_iff.mp types
    have fine := earlier index first others shape
    rw [typeOf] at fine
    simp only [Fine] at fine
    have this := ih p.1 inArgs _ _ _ ran apart' (same ▸ facts)
      (by rw [records, locals]; exact more _ fine.2 _)
    rw [same, locals, ← chosen name errors rfl] at this
    simp only [types, show p.2 = 1 from index]
    exact this
  · obtain ⟨scope, made, body⟩ := done_of_bind body
    cases made
    obtain ⟨_, ran, _⟩ := done_of_bind body
    exact ih p.1 inArgs _ _ _ ran apart facts names

private theorem found_global (s : reader_private% Scope) (t : Token) (raw resolved : String)
    (d : Decl Ty) (h : (reader_private% global) s t raw resolved = .ok d) :
    ((reader_private% Scope.previous) s).find? (·.name.text == resolved) = some d := by
  rw [reader_unfolded% global] at h
  split at h
  · obtain ⟨_, _, h⟩ := done_of_bind h
    split at h
    · rename_i found
      cases h
      exact found
    · cases h
  · cases h

/-- The labels of a record literal, read beside the types of their values, are fields of the
record, each with that type. -/
private theorem labels_typed (layout : List (String × Ty)) (labels : List Token) (types : List Ty)
    (length : labels.length = types.length) (seen : List String)
    (out : List String × List Ty)
    (read : (forIn labels (seen, Std.toStream types) fun label state =>
      match Std.Stream.next? state.2 with
      | none => pure (ForInStep.done (state.1, state.2))
      | some (fieldTy, rest) => do
        (reader_private% ensureAt) label
          (!state.1.contains label.text && layout.lookup label.text == some fieldTy)
        pure (ForInStep.yield (label.text :: state.1, rest)) : Except String _) = .ok out) :
    ∀ p ∈ labels.zip types, layout.lookup p.1.text = some p.2 := by
  induction labels generalizing types seen with
  | nil => intro p m; cases m
  | cons label rest more =>
    cases types with
    | nil => cases length
    | cons first others =>
      rw [List.forIn_cons] at read
      obtain ⟨step, one, read⟩ := done_of_bind read
      change ((reader_private% ensureAt) label _ >>= fun _ =>
        (pure (ForInStep.yield (label.text :: seen, Std.toStream others)) : Except String _)) = _ at one
      obtain ⟨_, checked, one⟩ := done_of_bind one
      cases one
      have good := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      intro p m
      rcases List.mem_cons.mp m with rfl | m
      · exact good.2
      · exact more others (by simpa using length) _ read p m

/-- A record type that the reader builds is the type of an earlier record. -/
private theorem record_of (src : Source) (known : List RecordDecl) (t : Token) (raw name : String)
    (layout : List (String × Ty))
    (h : (reader_private% dataType) src known t (.record raw []) [] = .ok (.record name layout)) :
    ∃ record ∈ known, record.ty = .record name layout := by
  rw [reader_unfolded% dataType] at h
  dsimp only at h
  obtain ⟨full, _, h⟩ := done_of_bind h
  split at h
  · rename_i decl found
    cases h' : decl.ty <;> rw [h'] at h <;> cases h
    exact ⟨decl, List.mem_of_find?_eq_some found, h'⟩
  · cases h

-- One way of reading the checks serves several operations, each of which uses part of it.
set_option linter.unusedSimpArgs false in
/-- The reader accepts only typed trees. -/
theorem typed_of_term (typed : K) (raw : Raw) (s : reader_private% Scope) (u : Unit)
    (h : (reader_private% term) s raw typed = .ok u) (apart : Apart s)
    (facts : Facts (signature s))
    (names : FineLocals ((reader_private% Scope.records) s) ((reader_private% Scope.locals) s)) :
    Typed (signature s) ((reader_private% Scope.locals) s) typed := by
  match typed, h with
  | .node t ty op args, h =>
  rw [reader_unfolded% term] at h
  obtain ⟨r, _, rawOp, children⟩ := raw
  dsimp only at h
  obtain ⟨_, first, h⟩ := done_of_bind h
  have size : children.length = args.length := by
    have := ensured first
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have ih : ∀ a ∈ args, ∀ raw (scope : reader_private% Scope) (u : Unit),
      (reader_private% term) scope raw a = .ok u → Apart scope → Facts (signature scope) →
        FineLocals ((reader_private% Scope.records) scope) ((reader_private% Scope.locals) scope) →
        Typed (signature scope) ((reader_private% Scope.locals) scope) a :=
    fun a _ raw scope u h apart facts names => typed_of_term a raw scope u h apart facts names
  have node : Shape (signature s) ((reader_private% Scope.locals) s) ty op args →
      (∀ name, op = .bind name → name = t.text) →
      (∀ name errors, op = .cases name errors → name = t.text) →
      ∀ u : Unit, (do
        for _step : pair in (children.zip args).zipIdx do
          let scope ← match op, args.map Tree.ty, pair.2 with
            | .bind _, a :: _, 1 | .cases .., .outcome a _ :: _, 1 => (reader_private% extend) s t a
            | _, _, _ => pure s
          (reader_private% term) scope pair.1.1 pair.1.2
        : Except String Unit) = .ok u →
      Typed (signature s) ((reader_private% Scope.locals) s) (.node t ty op args) :=
    fun shape bound chosen u loop => by
      have typed := children_typed s t op children args u size apart bound chosen facts names ih loop
      refine .node shape (fine_of_shape facts names shape fun a member => ?_) typed
      obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
      have one := typed (args[index], index) (List.mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_getElem inside))
      revert one
      generalize args[index] = child
      intro one
      cases one with
      | node _ fine _ => exact fine
  split at h
  all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
  case h_13 =>
    obtain ⟨name, _, h⟩ := done_of_bind h
    split at h
    · rename_i table found
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨_, none⟩, same⟩, typed⟩ := facts
      have empty : args = [] := List.isEmpty_iff.mp none
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      subst empty
      exact ⟨table, List.mem_of_find?_eq_some found,
        by rw [same]; exact beq_iff_eq.mp (List.find?_some (p := fun x : TableDecl => x.name.text == name) found),
          typed⟩
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_14 =>
    obtain ⟨_, checked, h⟩ := done_of_bind h
    have empty : args = [] := List.isEmpty_iff.mp (ensured checked)
    split at h
    · rename_i localTy found
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨rfl, rfl⟩ := facts
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      subst empty
      exact .inl found
    · obtain ⟨d, found, h⟩ := done_of_bind h
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      have where_ := found_global _ _ _ _ _ found
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      subst empty
      refine .inr ⟨?_, d, where_, facts.1, facts.2⟩
      have named := List.find?_some where_
      simp only [beq_iff_eq] at named
      rw [← named]
      exact apart d (List.mem_of_find?_eq_some where_)
  case h_15 =>
    obtain ⟨d, found, h⟩ := done_of_bind h
    obtain ⟨_, checked, loop⟩ := done_of_bind h
    have facts := ensured checked
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
    obtain ⟨⟨⟨calls, constant⟩, output⟩, types⟩ := facts
    refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
    exact ⟨d, found_global _ _ _ _ _ found, calls, constant, output, types⟩
  case h_16 =>
    obtain ⟨expected, known, h⟩ := done_of_bind h
    split at h
    · rename_i recordName layout
      obtain ⟨_, checked, h⟩ := done_of_bind h
      obtain ⟨out, read, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨⟨same, named⟩, labelled⟩, count⟩, fields⟩ := facts
      rw [labelled] at read count fields
      have typed := labels_typed layout _ _ (by rw [List.length_map]; exact count) _ _ read
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      rw [← named]
      exact ⟨layout, same, by rw [same]; exact record_of _ _ _ _ _ _ known, count, fields, typed⟩
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_17 =>
    split at h
    · rename_i name layout kinds
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨rfl, _⟩, found⟩ := facts
      obtain ⟨a, rfl, kind⟩ := List.map_eq_singleton_iff.mp kinds
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact ⟨name, layout, kind, found⟩
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_18 =>
    obtain ⟨_, _, h⟩ := done_of_bind h
    split at h
    all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
    case h_1 =>
      split at h
      · rename_i name capacity payload table
        split at h
        · rename_i record found
          obtain ⟨_, checked, loop⟩ := done_of_bind h
          have facts := ensured checked
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
          obtain ⟨⟨_, key⟩, typed⟩ := facts
          refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
          exact ⟨_, _, _, record, table, found, key, typed⟩
        · obtain ⟨_, bad, _⟩ := done_of_bind h
          cases bad
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_2 =>
      split at h
      · rename_i table
        obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
        obtain ⟨⟨_, slots⟩, typed⟩ := facts
        simp only [List.cons.injEq, and_true] at slots
        refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
        exact ⟨⟨_, _, _, table⟩, slots.1, slots.2.1, slots.2.2, typed⟩
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_3 =>
      split at h
      · rename_i table
        obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
        obtain ⟨⟨_, key⟩, typed⟩ := facts
        refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
        exact ⟨⟨_, _, _, table⟩, key, typed⟩
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_4 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact facts
    case h_5 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact facts
    case h_6 =>
      obtain ⟨_, checked, h⟩ := done_of_bind h
      have operands := ensured checked
      rw [beq_iff_eq] at operands
      split at h
      all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
      all_goals
        obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at facts
        refine node ⟨operands, ?_⟩ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      case h_1 | h_2 =>
        exact .inl ⟨by simp, facts.1.imp id (·.2), facts.2⟩
      case h_3 | h_4 | h_5 | h_6 =>
        exact .inr (.inl ⟨by simp, facts.1.imp id (·.2), facts.2⟩)
      case h_7 | h_8 => exact .inr (.inr (.inl ⟨by simp, facts⟩))
      case h_9 | h_10 | h_11 => exact .inr (.inr (.inr ⟨by simp, facts⟩))
    case h_7 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact facts
    case h_8 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact ⟨facts.1.2, facts.2⟩
    case h_9 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      simp only [List.map_eq_cons_iff] at facts
      obtain ⟨guard, _, rfl, isBool, yes, _, rfl, isYes, no, _, rfl, isNo, rest⟩ := facts
      obtain rfl := List.map_eq_nil_iff.mp rest
      refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
      exact ⟨isBool, isYes, isNo⟩
    case h_10 =>
      split at h
      · obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
        refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
        exact ⟨_, _, rfl, facts.1, facts.2⟩
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_11 =>
      split at h
      · obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
        refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k) _ loop
        exact ⟨_, _, rfl, facts.1, by simpa using facts.2⟩
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_12 =>
      obtain ⟨_, checked, loop⟩ := done_of_bind h
      have facts := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
      refine node facts.2 (fun _ k => by cases k; exact facts.1) (fun _ _ k => by cases k) _ loop
    case h_13 =>
      split at h
      · rename_i payload reasons outcome
        obtain ⟨_, checked, loop⟩ := done_of_bind h
        have facts := ensured checked
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
        obtain ⟨⟨⟨named, count⟩, same⟩, results⟩ := facts
        refine node ?_ (fun _ k => by cases k) (fun _ _ k => by cases k; exact named) _ loop
        simp only [List.map_cons, List.tail_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq,
          List.all_eq_true, List.mem_map] at results
        refine ⟨_, _, outcome, by simpa using count, same, results.1, fun b m => ?_⟩
        exact results.2 _ ⟨b, m, rfl⟩
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
termination_by sizeOf typed
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : a ∈ args)
  simp only [Tree.node.sizeOf_spec]
  omega

end Pendula.Proof
