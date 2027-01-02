import Pendula.TranslationNoTable
import Pendula.TranslationCall

/-!
Everything that `Reader.validate` accepts is `Checked`: the induction on the program (`simulates`)
assumes nothing that the reader does not guarantee.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "reader_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId))

local elab "reader_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "typed_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.TranslationTyped (`Pendula.Proof ++ n.getId))

namespace Pendula.Proof

open Pendula.Front

deriving instance ReflBEq, LawfulBEq for RecordDecl, TableDecl

private instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq _ _
  rfl := Ty.beq_refl _

private theorem ensured {t : Token} {ok : Bool} {u : Unit}
    (h : (reader_private% ensureAt) t ok = .ok u) : ok = true := by
  rw [reader_unfolded% ensureAt] at h
  cases ok
  · cases h
  · rfl

private theorem done_of_bind {α β : Type} {a : Except String α} {f : α → Except String β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-! ### A later record changes no fine type -/

/-- `more` declares every record of `records` under the same name. -/
def Extends (records more : List RecordDecl) : Prop :=
  ∀ name record, records.find? (·.name.text == name) = some record →
    more.find? (·.name.text == name) = some record

theorem Extends.cons {records : List RecordDecl} {decl : RecordDecl}
    (fresh : records.any (·.name.text == decl.name.text) = false) :
    Extends records (decl :: records) := by
  intro name record found
  rw [List.find?_cons]
  cases same : decl.name.text == name
  · exact found
  · have member := List.mem_of_find?_eq_some found
    have named := List.find?_some found
    rw [beq_iff_eq] at same
    rw [← same] at named
    exact absurd named (List.any_eq_false.mp fresh record member)

mutual
theorem Fine.mono {records more : List RecordDecl} (later : Extends records more) :
    ∀ ty : Ty, Fine records ty → Fine more ty
  | .record _ fields, h => by
    simp only [Fine] at h ⊢
    exact ⟨h.1, FineFields.mono later fields h.2⟩
  | .table _ _ _, h => by
    simp only [Fine] at h ⊢
    obtain ⟨two, record, found, layout⟩ := h
    exact ⟨two, record, later _ _ found, layout⟩
  | .outcome payload _, h => by
    simp only [Fine] at h ⊢
    exact ⟨h.1, Fine.mono later payload h.2⟩
  | .i32, _ => by simp only [Fine]
  | .bool, _ => by simp only [Fine]
  | .math, _ => by simp only [Fine]
  | .vector, _ => by simp only [Fine]

theorem FineFields.mono {records more : List RecordDecl} (later : Extends records more) :
    ∀ fields : List (String × Ty), FineFields records fields → FineFields more fields
  | [], _ => by simp only [FineFields]
  | (_, ty) :: rest, h => by
    simp only [FineFields] at h ⊢
    exact ⟨h.1, Fine.mono later ty h.2.1, FineFields.mono later rest h.2.2⟩
end

/-- The records and tables read so far have fine types. -/
structure Known (records : List RecordDecl) (tables : List TableDecl) : Prop where
  records_fine : ∀ r ∈ records, Fine records r.ty
  tables_fine : ∀ t ∈ tables, Fine records t.ty

/-! ### What the reader builds -/

private theorem data_fine {records : List RecordDecl} {tables : List TableDecl}
    (known : Known records tables) (src : Source) (token : Token) (raw ty : Ty)
    (visible : List TableDecl) (sub : ∀ t ∈ visible, t ∈ tables)
    (h : (reader_private% dataType) src records token raw visible = .ok ty) :
    ty ≠ .math ∧ Fine records ty := by
  rw [reader_unfolded% dataType] at h
  split at h
  · cases h
    exact ⟨(by intro c; cases c), by simp only [Fine]⟩
  · cases h
    exact ⟨(by intro c; cases c), by simp only [Fine]⟩
  · cases h
  · obtain ⟨full, _, h⟩ := done_of_bind h
    split at h
    · rename_i decl found
      cases h
      exact ⟨(by intro c; cases c), known.records_fine _ (List.mem_of_find?_eq_some found)⟩
    · split at h
      · rename_i decl found
        cases h
        exact ⟨(by intro c; cases c),
          known.tables_fine _ (sub _ (List.mem_of_find?_eq_some found))⟩
      · cases h
  · cases h

/-- No data type is a `Result`. -/
private theorem data_not_outcome {records : List RecordDecl} {visible : List TableDecl}
    (src : Source) (token : Token) (raw ty : Ty)
    (h : (reader_private% dataType) src records token raw visible = .ok ty) :
    ∀ payload reasons, ty ≠ .outcome payload reasons := by
  intro payload reasons is
  subst is
  rw [reader_unfolded% dataType] at h
  split at h
  · cases h
  · cases h
  · cases h
  · obtain ⟨full, _, h⟩ := done_of_bind h
    split at h
    · rename_i decl found
      have is : decl.ty = .outcome payload reasons := Except.ok.inj h
      unfold RecordDecl.ty at is
      cases is
    · split at h
      · rename_i decl found
        have is : decl.ty = .outcome payload reasons := Except.ok.inj h
        unfold TableDecl.ty at is
        cases is
      · cases h
  · cases h

private theorem eraseDups_length (l : List String) : l.eraseDups.length ≤ l.length := by
  generalize bound : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a rest =>
      rw [List.eraseDups_cons]
      have shorter := List.length_filter_le (fun b => !b == a) rest
      simp only [List.length_cons] at bound ⊢
      have := ih (rest.filter fun b => !b == a).length (by omega) _ rfl
      omega

private theorem nodup_of_eraseDups (l : List String) (same : l.eraseDups = l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.eraseDups_cons] at same
    have tail := (List.cons.inj same).2
    have shorter := eraseDups_length (rest.filter fun b => !b == a)
    rw [tail] at shorter
    have all : rest.filter (fun b => !b == a) = rest :=
      List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp
        (Nat.le_antisymm (List.length_filter_le _ _) shorter))
    rw [all] at tail
    refine List.nodup_cons.mpr ⟨fun member => ?_, ih tail⟩
    have := List.filter_eq_self.mp all a member
    simp at this

/-- What `mapM` returns, element by element. -/
private theorem mapped {α β : Type} {f : α → Except String β} {l : List α} {out : List β}
    (h : l.mapM f = .ok out) {key : β → String} {from_ : α → String}
    (keys : ∀ a b, f a = .ok b → key b = from_ a) :
    out.map key = l.map from_ ∧ ∀ b ∈ out, ∃ a ∈ l, f a = .ok b := by
  induction l generalizing out with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun b m => by cases m⟩
  | cons a rest ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, first, h⟩ := done_of_bind h
    obtain ⟨bs, others, h⟩ := done_of_bind h
    cases h
    obtain ⟨names, each⟩ := ih others
    refine ⟨by rw [List.map_cons, List.map_cons, names, keys a b first], fun c member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a, List.mem_cons_self .., first⟩
    · obtain ⟨x, inside, read⟩ := each c member
      exact ⟨x, List.mem_cons_of_mem _ inside, read⟩

/-- The names and types of fine fields, as `FineFields` states them. -/
private theorem fine_fields_of {records : List RecordDecl} (fields : List (String × Ty))
    (each : ∀ p ∈ fields, p.2 ≠ .math ∧ Fine records p.2) : FineFields records fields := by
  induction fields with
  | nil => simp only [FineFields]
  | cons p rest ih =>
    simp only [FineFields]
    exact ⟨(each p (List.mem_cons_self ..)).1, (each p (List.mem_cons_self ..)).2,
      ih fun q m => each q (List.mem_cons_of_mem _ m)⟩

private theorem fields_read {records : List RecordDecl} {tables : List TableDecl}
    (known : Known records tables) (src : Source) (raw decl : RecordDecl)
    (h : (reader_private% readFields) src records raw = .ok decl) :
    records.any (·.name.text == decl.name.text) = false ∧ Fine records decl.ty := by
  rw [reader_unfolded% readFields] at h
  obtain ⟨_, checked, h⟩ := done_of_bind h
  obtain ⟨fields, read, h⟩ := done_of_bind h
  obtain ⟨_, _, h⟩ := done_of_bind h
  cases h
  have ok := ensured checked
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  refine ⟨ok.1.1.2, ?_⟩
  obtain ⟨names, each⟩ := mapped read (key := fun p => p.1.text) (from_ := fun p => p.1.text)
    (fun a b done => by
      obtain ⟨_, _, done⟩ := done_of_bind done
      cases done
      rfl)
  unfold RecordDecl.ty
  simp only [Fine]
  refine ⟨?_, fine_fields_of _ fun p member => ?_⟩
  · rw [List.map_map]
    change (fields.map fun p => p.1.text).Nodup
    rw [names]
    exact nodup_of_eraseDups _ ok.1.1.1.2
  · obtain ⟨field, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨entry, _, done⟩ := each field inside
    obtain ⟨ty, typed, done⟩ := done_of_bind done
    cases done
    exact data_fine known src _ _ _ [] (fun t m => by cases m) typed

private theorem table_read {records : List RecordDecl} {tables : List TableDecl}
    (src : Source) (raw decl : TableDecl)
    (h : (reader_private% readTable) src records tables raw = .ok decl) :
    Fine records decl.ty := by
  rw [reader_unfolded% readTable] at h
  obtain ⟨payload, _, h⟩ := done_of_bind h
  split at h
  · rename_i record found
    obtain ⟨_, layout, h⟩ := done_of_bind h
    obtain ⟨_, checked, h⟩ := done_of_bind h
    cases h
    have shape := ensured layout
    have ok := ensured checked
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    unfold TableDecl.ty
    simp only [Fine]
    exact ⟨ok.1.1.1.1.1, record, found, eq_of_beq shape⟩
  · cases h

/-! ### Loops and lookups -/

/-- A loop that never stops early keeps what each turn keeps. -/
private theorem looped {α σ : Type} {l : List α} {f : α → σ → Except String (ForInStep σ)}
    (I : σ → Prop) {s r : σ} (h : forIn l s f = .ok r) (start : I s)
    (step : ∀ x ∈ l, ∀ s r', f x s = .ok r' → I s → ∃ s', r' = .yield s' ∧ I s') : I r := by
  induction l generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    exact start
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨turn, first, h⟩ := done_of_bind h
    obtain ⟨s', rfl, kept⟩ := step x (List.mem_cons_self ..) s turn first start
    exact ih h kept (fun y m => step y (List.mem_cons_of_mem _ m))

private theorem find_reverse {α : Type} (key : α → String) (name : String) (l : List α)
    (distinct : (l.map key).Nodup) :
    l.reverse.find? (fun x => key x == name) = l.find? (fun x => key x == name) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.reverse_cons, List.find?_append, ih distinct.2, List.find?_cons]
    cases same : key a == name
    · simp [same]
    · have absent : rest.find? (fun x => key x == name) = none := by
        refine List.find?_eq_none.mpr fun x member named => distinct.1 ?_
        rw [beq_iff_eq] at same named
        exact List.mem_map.mpr ⟨x, member, named.trans same.symm⟩
      simp [absent, same]

private theorem lookup_reverse {β : Type} (name : String) (l : List (String × β))
    (distinct : (l.map (·.1)).Nodup) : l.reverse.lookup name = l.lookup name := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨key, value⟩ := a
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.reverse_cons, List.lookup_append, ih distinct.2, List.lookup_cons]
    cases same : name == key
    · simp [List.lookup_cons, same]
    · have absent : rest.lookup name = none := by
        refine List.lookup_eq_none_iff.mpr fun p member => ?_
        rw [beq_iff_eq] at same
        rw [bne_iff_ne]
        intro is
        exact distinct.1 (List.mem_map.mpr ⟨p, member, is.symm.trans same⟩)
      simp [absent, List.lookup_cons, same]

/-! ### Typed trees and checked signatures do not depend on the order of the names -/

private theorem retyped {s : Signature} {locals other : List (String × Ty)} {e : K}
    (typed : Typed s locals e) (same : ∀ name, locals.lookup name = other.lookup name) :
    Typed s other e := by
  induction typed generalizing other with
  | @node locals t ty op args shape fine _ ih =>
    refine .node ?_ fine fun p member => ih p member fun name => ?_
    · unfold Shape at shape ⊢
      split <;> simp only [same] at shape <;> exact shape
    · unfold childLocals
      split
      · rw [List.lookup_cons, List.lookup_cons, same]
      · rw [List.lookup_cons, List.lookup_cons, same]
      · exact same name

private theorem Checked.relabel {s more : Signature} (checked : Checked s) (facts : Facts more)
    (same : ∀ name, more.program.find? (·.name.text == name) =
      s.program.find? (·.name.text == name)) : Checked more := by
  cases checked with
  | mk _ before each deeper =>
    refine .mk facts before (fun name d found function => ?_) (fun name d found function => ?_)
    · rw [same] at found
      have old := each name d found function
      exact { old with earlier := fun n declared is => by rw [same]; exact old.earlier n declared is }
    · rw [same] at found
      exact deeper name d found function

private theorem Checked.facts {s : Signature} (checked : Checked s) : Facts s := by
  cases checked with
  | mk facts => exact facts

/-- The names that a declaration's body is read with. -/
def parameterTypes (d : Decl Ty) : List (String × Ty) := d.params.map fun p => (p.1.text, p.2)

/-- What the reader accepted of `d`, read after the declarations of `before`. -/
structure Declared (before : Signature) (d : Decl Ty) : Prop where
  checked : Checked ⟨before.program, before.records, before.tables, d.output, false⟩
  constant : d.constant = true →
    Typed ⟨before.program, before.records, before.tables, d.output, false⟩ (parameterTypes d)
        d.body ∧ NoTable d.body ∧
      (∀ x ∈ before.program, (parameterTypes d).lookup x.name.text = none) ∧
      d.body.ty = d.output ∧ (d.output = .i32 ∨ d.output = .bool)
  function : d.constant = false → Callee (d :: before.program) before d
  errors : ∀ payload reasons, d.output = .outcome payload reasons → reasons.Nodup

/-- What holds of the declarations read so far. -/
private structure Read (records : List RecordDecl) (tables : List TableDecl)
    (previous : Program) : Prop where
  known : Known records tables
  distinct : (records.map (·.name.text)).Nodup
  functions : (previous.map (·.name.text)).Nodup
  named : ∀ d ∈ previous, d.name.text ≠ "result"
  checked : Checked ⟨previous, records, tables, .bool, false⟩
  each : ∀ front d back, previous.reverse = front ++ d :: back →
    ∃ records tables, Declared ⟨front.reverse, records, tables, .bool, false⟩ d

private theorem Read.start : Read [] [] [] := by
  have facts : Facts ⟨[], [], [], .bool, false⟩ :=
    ⟨nofun, nofun, nofun, by simp only [Fine]⟩
  exact ⟨⟨nofun, nofun⟩, List.nodup_nil, List.nodup_nil, nofun,
    .mk facts (fun _ => ⟨[], [], [], .bool, false⟩) nofun nofun, fun front d back is => by
      cases front <;> cases is⟩

private theorem unused {α : Type} {key : α → String} {l : List α} {name : String}
    (fresh : l.any (fun x => key x == name) = false) : name ∉ l.map key := by
  intro member
  obtain ⟨x, inside, named⟩ := List.mem_map.mp member
  exact List.any_eq_false.mp fresh x inside (by rw [named]; exact beq_self_eq_true _)

private theorem Read.record {records : List RecordDecl} {tables : List TableDecl}
    {previous : Program} (read : Read records tables previous) {decl : RecordDecl}
    (fresh : records.any (·.name.text == decl.name.text) = false) (fine : Fine records decl.ty) :
    Read (decl :: records) tables previous := by
  have later := Extends.cons fresh
  have known : Known (decl :: records) tables := by
    refine ⟨fun r member => ?_, fun t member => Fine.mono later _ (read.known.tables_fine t member)⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact Fine.mono later _ fine
    · exact Fine.mono later _ (read.known.records_fine r member)
  have old := read.checked.facts
  refine ⟨known, List.nodup_cons.mpr ⟨unused fresh, read.distinct⟩, read.functions, read.named,
    read.checked.relabel ⟨known.records_fine, known.tables_fine,
      fun d member => Fine.mono later _ (old.program d member), by simp only [Fine]⟩
      (fun _ => rfl), read.each⟩

private theorem Read.table {records : List RecordDecl} {tables : List TableDecl}
    {previous : Program} (read : Read records tables previous) {decl : TableDecl}
    (fine : Fine records decl.ty) : Read records (decl :: tables) previous := by
  have known : Known records (decl :: tables) := by
    refine ⟨read.known.records_fine, fun t member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact fine
    · exact read.known.tables_fine t member
  have old := read.checked.facts
  exact ⟨known, read.distinct, read.functions, read.named,
    read.checked.relabel ⟨known.records_fine, known.tables_fine, old.program, old.output⟩
      (fun _ => rfl), read.each⟩

private theorem Read.declaration {records : List RecordDecl} {tables : List TableDecl}
    {previous : Program} (read : Read records tables previous) {d : Decl Ty}
    (fresh : previous.any (·.name.text == d.name.text) = false) (output : Fine records d.output)
    (qualified : d.name.text ≠ "result")
    (constant : d.constant = true →
      Typed ⟨previous, records, tables, d.output, false⟩ (parameterTypes d) d.body ∧
        NoTable d.body ∧ (∀ x ∈ previous, (parameterTypes d).lookup x.name.text = none) ∧
        d.body.ty = d.output ∧ (d.output = .i32 ∨ d.output = .bool))
    (callee : d.constant = false → Callee (d :: previous) ⟨previous, records, tables, .bool, false⟩ d)
    (errors : ∀ payload reasons, d.output = .outcome payload reasons → reasons.Nodup) :
    Read records tables (d :: previous) := by
  have old := read.checked.facts
  have facts : Facts ⟨d :: previous, records, tables, .bool, false⟩ := by
    refine ⟨old.records, old.tables, fun x member => ?_, old.output⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact output
    · exact old.program x member
  refine ⟨read.known, read.distinct, List.nodup_cons.mpr ⟨unused fresh, read.functions⟩,
    fun x member => ?_, ?_, fun front x back is => ?_⟩
  · rcases List.mem_cons.mp member with rfl | member
    · exact qualified
    · exact read.named x member
  rotate_left
  · rw [List.reverse_cons] at is
    rcases List.eq_nil_or_concat back with rfl | ⟨rest, final, rfl⟩
    · obtain ⟨same, last⟩ := List.append_inj' is rfl
      cases last
      subst same
      rw [List.reverse_reverse]
      refine ⟨records, tables, ?_, constant, callee, errors⟩
      exact read.checked.relabel ⟨old.records, old.tables, old.program, output⟩ (fun _ => rfl)
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at is
      exact read.each front x rest (List.append_inj' is rfl).1
  have last : Checked ⟨previous, records, tables, d.output, false⟩ :=
    read.checked.relabel ⟨old.records, old.tables, old.program, output⟩ (fun _ => rfl)
  cases prior : read.checked with
  | mk _ before each deeper =>
    refine .mk facts
      (fun name => if d.name.text == name then ⟨previous, records, tables, .bool, false⟩
        else before name)
      (fun name x found function => ?_) (fun name x found function => ?_)
    all_goals
      rw [List.find?_cons] at found
      cases same : d.name.text == name <;> rw [same] at found
      <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · have kept := each name x found function
      refine { kept with earlier := fun n declared is => ?_ }
      have at_ := kept.earlier n declared is
      rw [List.find?_cons]
      cases hit : d.name.text == n
      · exact at_
      · have named := List.find?_some at_
        rw [beq_iff_eq] at hit
        rw [← hit] at named
        exact absurd named (List.any_eq_false.mp fresh _ (List.mem_of_find?_eq_some at_))
    · cases found
      exact callee function
    · exact deeper name x found function
    · cases found
      exact last

/-! ### The names that a declaration is read with -/

/-- Giving a declaration its parameters adds each of them, once, to the names that are read. -/
private theorem parameters (params : List (Token × Ty)) (s out : reader_private% Scope)
    (apart : (typed_private% Apart) s)
    (distinct : (((reader_private% Scope.locals) s).map (·.1)).Nodup)
    (h : (forIn params s fun (id, ty) scope => do
      let next ← (reader_private% extend) scope id ty
      pure (ForInStep.yield next) : Except String _) = .ok out) :
    (typed_private% Apart) out ∧ (typed_private% signature) out = (typed_private% signature) s ∧
      (reader_private% Scope.constant) out = (reader_private% Scope.constant) s ∧
      (reader_private% Scope.locals) out =
        (params.map fun p => (p.1.text, p.2)).reverse ++ (reader_private% Scope.locals) s ∧
      (((reader_private% Scope.locals) out).map (·.1)).Nodup := by
  induction params generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    exact ⟨apart, rfl, rfl, rfl, distinct⟩
  | cons p rest ih =>
    obtain ⟨id, ty⟩ := p
    rw [List.forIn_cons] at h
    obtain ⟨turn, first, h⟩ := done_of_bind h
    obtain ⟨next, made, first⟩ := done_of_bind first
    cases first
    have added := (typed_private% extended) s next id ty made apart
    have fresh : id.text ∉ ((reader_private% Scope.locals) s).map (·.1) := by
      rw [reader_unfolded% extend] at made
      obtain ⟨_, checked, _⟩ := done_of_bind made
      have ok := ensured checked
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
      have absent : (((reader_private% Scope.locals) s).lookup id.text).isSome = false :=
        ok.1.1.1.1.1.2
      intro member
      obtain ⟨q, inside, named⟩ := List.mem_map.mp member
      have := List.lookup_eq_none_iff.mp (Option.isSome_eq_false_iff.mp absent |>
        Option.isNone_iff_eq_none.mp) q inside
      rw [named] at this
      simp at this
    obtain ⟨apart', same, locals⟩ := added
    have flag : (reader_private% Scope.constant) next = (reader_private% Scope.constant) s := by
      rw [reader_unfolded% extend] at made
      obtain ⟨_, _, made⟩ := done_of_bind made
      cases made
      rfl
    obtain ⟨done, signed, kept, names, nodup⟩ := ih next apart'
      (by rw [locals, List.map_cons]; exact List.nodup_cons.mpr ⟨fresh, distinct⟩) h
    refine ⟨done, signed.trans same, kept.trans flag, ?_, nodup⟩
    rw [names, locals, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

/-- The loop over the clauses runs both checks on every clause. -/
private theorem each_clause (raws : List (Clause Unit)) (clauses : List (Clause Ty))
    (length : raws.length = clauses.length)
    (first second : Clause Unit → Clause Ty → Except String Unit)
    (out : List (Clause Ty))
    (h : (forIn raws (Std.toStream clauses) fun c state =>
      match Std.Stream.next? state with
      | none => pure (ForInStep.done state)
      | some (k, rest) => do
        first c k
        second c k
        pure (ForInStep.yield rest) : Except String _) = .ok out) :
    ∀ k ∈ clauses, ∃ c, first c k = .ok () ∧ second c k = .ok () := by
  induction raws generalizing clauses with
  | nil =>
    cases clauses with
    | nil => intro k m; cases m
    | cons => cases length
  | cons c others ih =>
    cases clauses with
    | nil => cases length
    | cons k rest =>
      rw [List.forIn_cons] at h
      obtain ⟨turn, one, h⟩ := done_of_bind h
      change (first c k >>= fun _ => second c k >>= fun _ =>
        (pure (ForInStep.yield rest) : Except String _)) = _ at one
      obtain ⟨⟨⟩, checked, one⟩ := done_of_bind one
      obtain ⟨⟨⟩, read, one⟩ := done_of_bind one
      cases one
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨c, checked, read⟩
      · exact ih rest (by simpa using length) h x member

/-- A declaration is named after its module. -/
private theorem not_result (owner name : String) : owner ++ "::" ++ name ≠ "result" := by
  intro same
  have := congrArg String.toList same
  rw [String.toList_append, String.toList_append] at this
  have member : ':' ∈ "result".toList := by
    rw [← this]
    exact List.mem_append_left _ (List.mem_append_right _ (by decide))
  exact absurd member (by decide)

/-! ### One declaration -/

/-- The scope in which the reader reads a clause, after the parameters. -/
private def clauseScope (scope : reader_private% Scope) (locals : List (String × Ty)) :
    reader_private% Scope :=
  (reader_private% Scope.mk) ((reader_private% Scope.src) scope)
    ((reader_private% Scope.previous) scope) ((reader_private% Scope.records) scope)
    ((reader_private% Scope.tables) scope) locals ((reader_private% Scope.output) scope) false true
    ((reader_private% Scope.constant) scope)

/-- What the reader has checked of a function once it accepts it makes it a checked one. -/
private theorem accepted {records : List RecordDecl} {tables : List TableDecl}
    {previous : Program} (read : Read records tables previous) {d : Decl Ty} {src : Source}
    (body : Raw) (scope : reader_private% Scope)
    (params : List (Token × Ty)) (same : params = d.params)
    (paramsFine : ∀ p ∈ params, Fine records p.2) (outputFine : Fine records d.output)
    (fresh : previous.any (·.name.text == d.name.text) = false)
    (qualified : d.name.text ≠ "result")
    (loaded : (forIn params ((reader_private% Scope.mk) src previous records tables [] d.output (!d.constant) false
        d.constant)
      fun (id, ty) scope => do
        let next ← (reader_private% extend) scope id ty
        pure (ForInStep.yield next) : Except String _) = .ok scope)
    (clausesRead : ∀ k ∈ d.clauses, ∃ c : Clause Unit,
      (c.label == k.label && c.pre == k.pre && k.expr.ty == Ty.bool) = true ∧
      (reader_private% term) (clauseScope scope
        (if c.pre = true then (reader_private% Scope.locals) scope
          else ("result", d.output) :: (reader_private% Scope.locals) scope))
        c.expr k.expr = .ok ())
    (bodyTy : d.body.ty = d.output)
    (bodyRead : (reader_private% term) scope body d.body = .ok ())
    (scalar : d.constant = true → d.output = .i32 ∨ d.output = .bool)
    (errors : ∀ payload reasons, d.output = .outcome payload reasons → reasons.Nodup) :
    Read records tables (d :: previous) := by
  subst same
  have start : (typed_private% Apart)
      ((reader_private% Scope.mk) src previous records tables [] d.output (!d.constant) false
        d.constant) :=
    fun _ _ => rfl
  obtain ⟨apart, signed, kept, names, distinct⟩ :=
    parameters d.params _ scope start List.nodup_nil loaded
  change (reader_private% Scope.locals) scope =
    (d.params.map fun p => (p.1.text, p.2)).reverse ++ [] at names
  rw [List.append_nil] at names
  rw [names, List.map_reverse] at distinct
  have order : ∀ name, ((reader_private% Scope.locals) scope).lookup name =
      (d.params.map fun p => (p.1.text, p.2)).lookup name := fun name => by
    rw [names, lookup_reverse name _ ((List.pairwise_reverse.mp distinct).imp Ne.symm)]
  have locals_fine : FineLocals records ((reader_private% Scope.locals) scope) := by
    intro name ty found
    rw [order] at found
    obtain ⟨front, back, split_, _⟩ := List.lookup_eq_some_iff.mp found
    have member : (name, ty) ∈ d.params.map fun p => (p.1.text, p.2) := by
      rw [split_]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨p, inside, is⟩ := List.mem_map.mp member
    cases is
    exact paramsFine p inside
  have old := read.checked.facts
  have facts : ∀ calls, Facts ⟨previous, records, tables, d.output, calls⟩ := fun _ =>
    ⟨old.records, old.tables, old.program, outputFine⟩
  have signature_ : ∀ (changed : reader_private% Scope),
      (reader_private% Scope.previous) changed = (reader_private% Scope.previous) scope →
      (reader_private% Scope.records) changed = (reader_private% Scope.records) scope →
      (reader_private% Scope.tables) changed = (reader_private% Scope.tables) scope →
      (reader_private% Scope.output) changed = (reader_private% Scope.output) scope →
      (typed_private% signature) changed =
        ⟨previous, records, tables, d.output, (reader_private% Scope.calls) changed⟩ := by
    intro changed a b c e
    change Signature.mk _ _ _ _ _ = _
    rw [a, b, c, e]
    exact congrArg (fun s : Signature =>
      Signature.mk s.program s.records s.tables s.output ((reader_private% Scope.calls) changed))
      signed
  have records_ : (reader_private% Scope.records) scope = records :=
    congrArg Signature.records signed
  have calls_ : (reader_private% Scope.calls) scope = !d.constant :=
    congrArg Signature.calls signed
  have typedClause : ∀ k ∈ d.clauses, k.expr.ty = .bool ∧
      Typed ⟨previous, records, tables, d.output, false⟩
        (if k.pre = true then d.params.map fun p => (p.1.text, p.2)
          else ("result", d.output) :: d.params.map fun p => (p.1.text, p.2)) k.expr := by
    intro k member
    obtain ⟨c, checked, readIt⟩ := clausesRead k member
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨_, kind⟩, boolean⟩ := checked
    refine ⟨boolean, ?_⟩
    have apart' : (typed_private% Apart) (clauseScope scope
        (if c.pre = true then (reader_private% Scope.locals) scope
          else ("result", d.output) :: (reader_private% Scope.locals) scope)) := by
      intro x member
      have earlier : x ∈ (reader_private% Scope.previous) scope := member
      have hidden := apart x earlier
      rw [show (reader_private% Scope.previous) scope = previous from
        congrArg Signature.program signed] at earlier
      show List.lookup x.name.text (if c.pre = true then (reader_private% Scope.locals) scope
        else ("result", d.output) :: (reader_private% Scope.locals) scope) = none
      split
      · exact hidden
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (read.named x earlier)]
        exact hidden
    have typed := typed_of_term k.expr c.expr _ () readIt apart'
      (by
        rw [signature_ (clauseScope scope _) rfl rfl rfl rfl]
        exact facts _)
      (by
        show FineLocals ((reader_private% Scope.records) scope) (if c.pre = true then _ else _)
        rw [records_]
        split
        · exact locals_fine
        · intro name ty found
          rw [List.lookup_cons] at found
          cases hit : name == "result" <;> rw [hit] at found
          · exact locals_fine _ _ found
          · cases found
            exact outputFine)
    rw [signature_ (clauseScope scope _) rfl rfl rfl rfl] at typed
    refine retyped typed fun name => ?_
    change (if c.pre = true then (reader_private% Scope.locals) scope
      else ("result", d.output) :: (reader_private% Scope.locals) scope).lookup name = _
    rw [kind]
    split
    · exact order name
    · rw [List.lookup_cons, List.lookup_cons, order]
  have typedBody := typed_of_term d.body body scope () bodyRead apart
    (by rw [signature_ scope rfl rfl rfl rfl]; exact facts _) (by rw [records_]; exact locals_fine)
  rw [signature_ scope rfl rfl rfl rfl, calls_] at typedBody
  refine read.declaration fresh outputFine qualified (fun constant => ?_) (fun function => ?_) errors
  · rw [constant] at typedBody
    refine ⟨retyped typedBody order, noTable_of_term d.body body scope () bodyRead
      (kept.trans constant), fun x member => ?_, bodyTy, scalar constant⟩
    have earlier : x ∈ (reader_private% Scope.previous) scope := by
      rw [show (reader_private% Scope.previous) scope = previous from
        congrArg Signature.program signed]
      exact member
    exact (order _).symm.trans (apart x earlier)
  rw [function] at typedBody
  refine
    { earlier := fun n declared is => ?_
      params := paramsFine
      before_ := fun c member pre => ?_
      body := retyped typedBody order
      bodyTy := bodyTy
      after := fun c member post => ?_ }
  · change previous.find? _ = some declared at is
    rw [List.find?_cons]
    cases hit : d.name.text == n
    · exact is
    · have named := List.find?_some is
      rw [beq_iff_eq] at hit
      rw [← hit] at named
      exact absurd named (List.any_eq_false.mp fresh _ (List.mem_of_find?_eq_some is))
  · obtain ⟨boolean, typed⟩ := typedClause c member
    rw [pre] at typed
    exact ⟨typed, boolean⟩
  · obtain ⟨boolean, typed⟩ := typedClause c member
    rw [post] at typed
    exact ⟨typed, boolean⟩

/-! ### The whole snapshot -/

private theorem read_of_validate (f : Snapshot.Frozen) (h : Reader.validate f = .ok ()) :
    Checked ⟨f.unit.program, f.unit.records, f.unit.tables, .bool, false⟩ ∧
      (f.unit.program.map (·.name.text)).Nodup ∧
      ∀ front d back, f.unit.program = front ++ d :: back →
        ∃ records tables, Declared ⟨front.reverse, records, tables, .bool, false⟩ d := by
  unfold Reader.validate at h
  dsimp only at h
  obtain ⟨sources, _, h⟩ := done_of_bind h
  obtain ⟨⟨rest, records, tables, previous, seen⟩, loop, h⟩ := done_of_bind h
  have final := looped
    (I := fun state : Program × List RecordDecl × List TableDecl × Program × List String =>
      Read state.2.1 state.2.2.1 state.2.2.2.1 ∧
        state.2.2.2.1.reverse ++ state.1 = f.unit.program)
    loop ⟨Read.start, rfl⟩ (fun src _ state turn done holds => by
      obtain ⟨rest, records, tables, previous, seen⟩ := state
      dsimp only at done
      obtain ⟨_, _, done⟩ := done_of_bind done
      obtain ⟨records', recordsLoop, done⟩ := done_of_bind done
      have withRecords : Read records' tables previous := by
        refine looped (I := fun r => Read r tables previous) recordsLoop holds.1
          (fun raw _ r turn done read => ?_)
        obtain ⟨decl, made, done⟩ := done_of_bind done
        cases done
        have facts := fields_read read.known src raw decl made
        exact ⟨_, rfl, read.record facts.1 facts.2⟩
      obtain ⟨tables', tablesLoop, done⟩ := done_of_bind done
      have withTables : Read records' tables' previous := by
        refine looped (I := fun t => Read records' t previous) tablesLoop withRecords
          (fun raw _ t turn done read => ?_)
        obtain ⟨decl, made, done⟩ := done_of_bind done
        cases done
        exact ⟨_, rfl, read.table (table_read src raw decl made)⟩
      obtain ⟨⟨rest', previous'⟩, declsLoop, done⟩ := done_of_bind done
      have withDecls := looped
        (I := fun state : Program × Program =>
          Read records' tables' state.2 ∧ state.2.reverse ++ state.1 = f.unit.program)
        declsLoop ⟨withTables, holds.2⟩ (fun raw _ state turn done holds => by
          obtain ⟨rest, previous⟩ := state
          obtain ⟨read, whole⟩ := holds
          dsimp only at done
          split at done
          case h_2 => cases done
          rename_i d _
          obtain ⟨params, paramsRead, done⟩ := done_of_bind done
          obtain ⟨names, each⟩ := mapped paramsRead (key := fun p => p.1.text)
            (from_ := fun p => p.1.text) (fun a b made => by
              obtain ⟨_, _, made⟩ := done_of_bind made
              cases made
              rfl)
          have paramsFine : ∀ p ∈ params, Fine records' p.2 := fun p member => by
            obtain ⟨entry, _, made⟩ := each p member
            obtain ⟨ty, typed, made⟩ := done_of_bind made
            cases made
            refine (data_fine read.known src _ _ _ _ (fun x m => ?_) typed).2
            split at m
            · cases m
            · exact m
          have visible : ∀ x : TableDecl, x ∈ tables' → x ∈ tables' := fun _ m => m
          split at done
          case h_1 payload errors _ =>
            obtain ⟨_, distinct, done⟩ := done_of_bind done
            obtain ⟨read_, typed, done⟩ := done_of_bind done
            obtain ⟨output, same, done⟩ := done_of_bind done
            cases same
            have payloadFine := data_fine read.known src _ _ _ _ visible typed
            have outputFine : Fine records' (.outcome read_ errors) := by
              simp only [Fine]
              exact payloadFine
            obtain ⟨_, checked, done⟩ := done_of_bind done
            obtain ⟨scope, loaded, done⟩ := done_of_bind done
            obtain ⟨_, clauseLoop, done⟩ := done_of_bind done
            obtain ⟨_, bodyTy, done⟩ := done_of_bind done
            obtain ⟨_, bodyRead, done⟩ := done_of_bind done
            cases done
            have ok := ensured checked
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
            have whole' := ok
            obtain ⟨⟨⟨⟨⟨⟨name, _⟩, sameParams⟩, sameOutput⟩, count⟩, kind⟩, fresh⟩ := whole'
            have full : d.name.text = src.name.text ++ "::" ++ raw.name.text :=
              congrArg Token.text name
            have clausesRead := each_clause raw.clauses d.clauses count _ _ _ clauseLoop
            have unrepeated : ∀ p reasons, d.output = .outcome p reasons → reasons.Nodup := by
              intro p reasons is
              have whole := ensured distinct
              simp only [Bool.and_eq_true, beq_iff_eq] at whole
              rw [← sameOutput] at is
              cases is
              exact nodup_of_eraseDups _ whole.2
            refine ⟨_, rfl, accepted read raw.body scope params sameParams paramsFine
              (sameOutput ▸ outputFine) (by rw [full]; exact fresh) (by rw [full]; exact not_result _ _) loaded
              (fun k member => ?_) (by rw [← sameOutput]; exact eq_of_beq (ensured bodyTy))
              bodyRead (by
                intro is
                simpa [is] using kind) unrepeated, ?_⟩
            · obtain ⟨c, one, two⟩ := clausesRead k member
              exact ⟨c, ensured one, two⟩
            · rw [List.reverse_cons, List.append_assoc]
              exact whole
          case h_2 =>
            obtain ⟨output, typed, done⟩ := done_of_bind done
            have outputFine : Fine records' output := by
              refine (data_fine read.known src _ _ _ _ (fun x m => ?_) typed).2
              split at m
              · cases m
              · exact m
            obtain ⟨_, checked, done⟩ := done_of_bind done
            obtain ⟨scope, loaded, done⟩ := done_of_bind done
            obtain ⟨_, clauseLoop, done⟩ := done_of_bind done
            obtain ⟨_, bodyTy, done⟩ := done_of_bind done
            obtain ⟨_, bodyRead, done⟩ := done_of_bind done
            cases done
            have ok := ensured checked
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
            have whole' := ok
            obtain ⟨⟨⟨⟨⟨⟨name, _⟩, sameParams⟩, sameOutput⟩, count⟩, kind⟩, fresh⟩ := whole'
            have full : d.name.text = src.name.text ++ "::" ++ raw.name.text :=
              congrArg Token.text name
            have clausesRead := each_clause raw.clauses d.clauses count _ _ _ clauseLoop
            have unrepeated : ∀ p reasons, d.output = .outcome p reasons → reasons.Nodup := by
              intro p reasons is
              rw [← sameOutput] at is
              exact (data_not_outcome _ _ _ _ typed p reasons is).elim
            refine ⟨_, rfl, accepted read raw.body scope params sameParams paramsFine
              (sameOutput ▸ outputFine) (by rw [full]; exact fresh) (by rw [full]; exact not_result _ _) loaded
              (fun k member => ?_) (by rw [← sameOutput]; exact eq_of_beq (ensured bodyTy))
              bodyRead (by
                intro is
                simpa [is] using kind) unrepeated, ?_⟩
            · obtain ⟨c, one, two⟩ := clausesRead k member
              exact ⟨c, ensured one, two⟩
            · rw [List.reverse_cons, List.append_assoc]
              exact whole)
      cases done
      exact ⟨_, rfl, withDecls⟩)
  obtain ⟨read, whole⟩ := final
  dsimp only at h read whole
  cases ended : rest.isEmpty <;> rw [ended] at h
  · cases h
  cases sameRecords : records.reverse == f.unit.records <;> rw [sameRecords] at h
  · cases h
  cases sameTables : tables.reverse == f.unit.tables <;> rw [sameTables] at h
  · cases h
  rw [List.isEmpty_iff.mp ended, List.append_nil] at whole
  rw [← eq_of_beq sameRecords, ← eq_of_beq sameTables, ← whole]
  have later : Extends records records.reverse := fun name record found => by
    rw [find_reverse (fun r : RecordDecl => r.name.text) name records read.distinct]
    exact found
  have old := read.checked.facts
  have distinct : (previous.reverse.map (·.name.text)).Nodup := by
    rw [List.map_reverse]
    exact List.pairwise_reverse.mpr (read.functions.imp Ne.symm)
  refine ⟨?_, distinct, read.each⟩
  refine read.checked.relabel ⟨fun r member => ?_, fun t member => ?_, fun d member => ?_,
    by simp only [Fine]⟩ fun name => ?_
  · exact Fine.mono later _ (read.known.records_fine r (List.mem_reverse.mp member))
  · exact Fine.mono later _ (read.known.tables_fine t (List.mem_reverse.mp member))
  · exact Fine.mono later _ (old.program d (List.mem_reverse.mp member))
  · exact find_reverse (fun d : Decl Ty => d.name.text) name previous read.functions

/-- Reading a declaration accepts only a function that is checked against what is before it. -/
theorem checked_of_validate (f : Snapshot.Frozen) (h : Reader.validate f = .ok ()) :
    Checked ⟨f.unit.program, f.unit.records, f.unit.tables, .bool, false⟩ :=
  (read_of_validate f h).1

/-- No two declarations of an accepted program have one name. -/
theorem names_of_validate (f : Snapshot.Frozen) (h : Reader.validate f = .ok ()) :
    (f.unit.program.map (·.name.text)).Nodup :=
  (read_of_validate f h).2.1

/-- What the reader accepted of each declaration, after those before it. -/
theorem declared_of_validate (f : Snapshot.Frozen) (h : Reader.validate f = .ok ()) :
    ∀ front d back, f.unit.program = front ++ d :: back →
      ∃ records tables, Declared ⟨front.reverse, records, tables, .bool, false⟩ d :=
  (read_of_validate f h).2.2

end Pendula.Proof
