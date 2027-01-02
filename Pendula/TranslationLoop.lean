import Pendula.TranslationInduction
import Pendula.TranslationReaderChecked
import Pendula.TranslationTypes

/-!
The loop of `obligations`: each function is described against constants that stand, on every
assignment, for the values of the unit.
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

/-- What the translation keeps of the constants declared in `front`. -/
structure Kept (unit : UnitK) (front : Program) (syms : List (String × Sym)) : Prop where
  fixed : ∀ name x, syms.lookup name = some x → Fixed x ∧ name ∈ front.map (·.name.text)
  known : ∀ name d, front.find? (·.name.text == name) = some d → d.constant = true →
    ∃ x value, syms.lookup name = some x ∧ unit.constants.lookup name = some value ∧
      Stands [] d.output x value

/-- A number or a Boolean that reads no variable stands for its value on every assignment. -/
private theorem stands_fixed {ty : Ty} (scalar : ty = .i32 ∨ ty = .bool) {x : Sym} {value : Value}
    (fixed : Fixed x) (stands : Stands [] ty x value) (v : Assignment) :
    Stands v ty x value ∧ (evaluator_private% valueMatches) ty value = true := by
  have fits : (evaluator_private% valueMatches) ty value = true := by
    rcases stands.typed with ⟨math, _⟩ | fits
    · rcases scalar with is | is <;> rw [is] at math <;> cases math
    · exact fits
  have denotes := stands.denotes
  refine ⟨⟨?_, stands.typed, ?_⟩, fits⟩
  · cases x with
    | num n =>
      cases value <;> simp only [Denotes] at denotes ⊢
      rw [denotes]
      exact fixed.value _ _
    | flag f =>
      cases value <;> simp only [Denotes] at denotes ⊢
      rw [denotes]
      exact Still.eval (by simpa only [Fixed] using fixed) _ _
    | record => cases value <;> rcases scalar with rfl | rfl <;> simp [Denotes] at denotes
    | table => simp only [Fixed] at fixed
    | success => simp only [Fixed] at fixed
    | failure => simp only [Fixed] at fixed
  · cases x <;> rcases scalar with rfl | rfl <;> simp only [Short]
    all_goals simp only [Fixed] at fixed

/-- Kept constants stand for their values on every assignment. -/
theorem Kept.constants {unit : UnitK} {front program : Program} {syms : List (String × Sym)}
    (kept : Kept unit front syms)
    (same : ∀ name, program.find? (·.name.text == name) = front.find? (·.name.text == name))
    (scalar : ∀ d ∈ front, d.constant = true → d.output = .i32 ∨ d.output = .bool)
    (v : Assignment) : Constants v program syms unit.constants := by
  intro name d found constant
  rw [same] at found
  obtain ⟨x, value, named, held, stands⟩ := kept.known name d found constant
  have got := stands_fixed (scalar d (List.mem_of_find?_eq_some found) constant)
    (kept.fixed name x named).1 stands v
  exact ⟨x, value, named, held, got⟩

/-- The context that `obligations` describes a declaration in. -/
abbrev rootContext (unit : UnitK) (syms : List (String × Sym)) (d : Decl Ty) :
    semantics% Context :=
  (semantics% Context.mk) unit.program syms d [] none (!unit.tables.isEmpty)

/-- `o` is one function of the program, described against the constants before it. -/
def Described (unit : UnitK) (o : Obligation) : Prop :=
  ∃ (front back : Program) (syms : List (String × Sym)) (w w' : semantics% Work) (model : Model),
    unit.program = front ++ o.decl :: back ∧ o.decl.constant = false ∧ Kept unit front syms ∧
      ((semantics% describe) (rootContext unit syms o.decl)).run w = .ok (model, w') ∧
      o.model = model.budgeted ∧
      (o.sites = if model.fits then (semantics% Work.sites) w'
        else #[Obligation.overBudgetSite]) ∧ (semantics% Work.sites) w = #[]

private theorem forIn_prefix {α σ : Type} {body : α → σ → Except String (ForInStep σ)}
    (all : List α) (keeps : List α → σ → Prop)
    (turn : ∀ front x back s step, all = front ++ x :: back → body x s = .ok step →
      keeps front s → ∃ s', step = .yield s' ∧ keeps (front ++ [x]) s') :
    ∀ (rest front : List α) (s out : σ), all = front ++ rest → forIn rest s body = .ok out →
      keeps front s → keeps all out := by
  intro rest
  induction rest with
  | nil =>
    intro front s out whole h kept
    cases h
    rw [whole, List.append_nil]
    exact kept
  | cons x rest ih =>
    intro front s out whole h kept
    rw [List.forIn_cons] at h
    cases ran : body x s with
    | error e => rw [ran] at h; cases h
    | ok step =>
      obtain ⟨s', rfl, next⟩ := turn front x rest s step whole ran kept
      rw [ran] at h
      exact ih (front ++ [x]) s' out (by rw [List.append_assoc]; exact whole) h next

private theorem absent {front back : Program} {d : Decl Ty}
    (distinct : ((front ++ d :: back).map (·.name.text)).Nodup) :
    d.name.text ∉ front.map (·.name.text) := by
  intro member
  rw [List.map_append, List.map_cons, List.nodup_append] at distinct
  exact distinct.2.2 _ member _ List.mem_cons_self rfl

/-- A constant that `obligations` accepts is kept, standing for the value of the unit. -/
private theorem keep_constant (f : Snapshot.Frozen) (validated : Reader.validate f = .ok ())
    {front back : Program} {d : Decl Ty} (whole : f.unit.program = front ++ d :: back)
    (constant : d.constant = true) {syms : List (String × Sym)} (kept : Kept f.unit front syms)
    (scalar : ∀ x ∈ front, x.constant = true → x.output = .i32 ∨ x.output = .bool)
    {w w' : semantics% Work} {trace : Flow} {value : Sym}
    (ran : (semantics% evaluate) (semantics% maxDepth) (rootContext f.unit syms d) d.body w =
      .ok (trace, w'))
    (returned : trace.run [] = .returned value) :
    Fixed value ∧ ∀ val, (match value with
        | .num n => val = .num (n.value [])
        | .flag b => val = .truth (b.eval [])
        | _ => False) → Stands [] d.output value val := by
  obtain ⟨records, tables, declared⟩ := declared_of_validate f validated front d back whole
  obtain ⟨typed, noTable, apart, bodyTy, output⟩ := declared.constant constant
  have distinct := names_of_validate f validated
  rw [whole] at distinct
  have own : (front.map (·.name.text)).Nodup := by
    rw [List.map_append] at distinct
    exact (List.nodup_append.mp distinct).1
  have same : ∀ name, front.reverse.find? (·.name.text == name) =
      front.find? (·.name.text == name) := fun name =>
    find_reverse (fun d : Decl Ty => d.name.text) name front own
  have got := constant_translated (ctx := rootContext f.unit syms d)
    (s := ⟨front.reverse, records, tables, d.output, false⟩) rfl
    (by intro payload errors is; rcases output with o | o <;> rw [o] at is <;> cases is)
    typed noTable rfl (fun name x found => (kept.fixed name x found).1)
    (fun name found => by
      cases hit : syms.lookup name with
      | none => exact (found hit).elim
      | some x =>
        obtain ⟨y, member, is⟩ := List.mem_map.mp (kept.fixed name x hit).2
        rw [← is]
        exact apart y (List.mem_reverse.mpr member))
    ran
  have fixed := got.1.run returned
  refine ⟨fixed, fun val is => ?_⟩
  have linked : Linked front.reverse f.unit.program := by
    intro name x found
    rw [same] at found
    rw [whole, List.find?_append, found]
    rfl
  have sim := simulates [] (runtime f.unit) (semantics% maxDepth)
    ⟨front.reverse, records, tables, d.output, false⟩ declared.checked
    (rootContext f.unit syms d) [] [] d.body w w' trace got.2 .nil
    (kept.constants same scalar []) linked linked ran
  rw [returned] at sim
  obtain ⟨found, _, stands⟩ := sim
  rw [bodyTy] at stands
  have denotes := stands.denotes
  have equal : found = val := by
    cases value with
    | num n => cases found <;> simp only [Denotes] at denotes; rw [denotes]; exact is.symm
    | flag b => cases found <;> simp only [Denotes] at denotes; rw [denotes]; exact is.symm
    | _ => exact is.elim
  exact equal ▸ stands

private theorem done_of_bind {α β : Type} {a : Except String α} {f : α → Except String β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem unnamed {α : Type} {x : Except String α} {f : String → String} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

/-- Rewritten, and not left to the kernel, which would unfold the translation to its depth. -/
private theorem run_eq {σ α : Type} (x : StateT σ (Except String) α) (w : σ) : x.run w = x w := rfl

/-- What the loop holds after reading `front`. -/
private structure Loop (unit : UnitK) (front : Program) (syms : List (String × Sym))
    (goals : Array Obligation) : Prop where
  kept : Kept unit front syms
  scalar : ∀ x ∈ front, x.constant = true → x.output = .i32 ∨ x.output = .bool
  described : ∀ o ∈ goals.toList, Described unit o

private theorem find_snoc (front : Program) (d : Decl Ty) (name : String) (x : Decl Ty)
    (found : (front ++ [d]).find? (·.name.text == name) = some x) :
    front.find? (·.name.text == name) = some x ∨
      (front.find? (·.name.text == name) = none ∧ d.name.text = name ∧ x = d) := by
  rw [List.find?_append] at found
  cases before : front.find? (·.name.text == name) with
  | some y => rw [before] at found; exact .inl found
  | none =>
    rw [before, Option.none_or, List.find?_cons] at found
    cases hit : d.name.text == name <;> rw [hit] at found
    · cases found
    · cases found
      exact .inr ⟨rfl, eq_of_beq hit, rfl⟩

/-- A function adds nothing to the constants that are kept. -/
private theorem Kept.function {unit : UnitK} {front : Program} {syms : List (String × Sym)}
    (kept : Kept unit front syms) {d : Decl Ty} (function : d.constant = false) :
    Kept unit (front ++ [d]) syms := by
  refine ⟨fun name x found => ?_, fun name x found constant => ?_⟩
  · refine ⟨(kept.fixed name x found).1, ?_⟩
    rw [List.map_append]
    exact List.mem_append_left _ (kept.fixed name x found).2
  · rcases find_snoc front d name x found with old | ⟨_, _, rfl⟩
    · exact kept.known name x old constant
    · rw [function] at constant
      cases constant

/-- Each obligation of an accepted snapshot is described against kept constants. -/
theorem described_kept (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) : ∀ o ∈ tasks, Described f.unit o := by
  unfold obligations at h
  obtain ⟨_, validated, h⟩ := done_of_bind h
  dsimp only at h
  obtain ⟨last, loop, h⟩ := done_of_bind h
  have kept := forIn_prefix f.unit.program
    (fun front (s : List (String × Sym) × Array Obligation) => Loop f.unit front s.1 s.2)
    ?turn f.unit.program [] ([], #[]) last rfl loop
    ⟨⟨nofun, nofun⟩, nofun, fun o member => by cases member⟩
  case turn =>
    intro front d back s step whole ran holds
    have declared := declared_of_validate f validated front d back whole
    split at ran
    · rename_i constant
      obtain ⟨records, tables, declared⟩ := declared
      have output := (declared.constant constant).2.2.2.2
      obtain ⟨⟨trace, work⟩, translated, ran⟩ := done_of_bind ran
      have translated := unnamed translated
      rw [run_eq] at translated
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := done_of_bind ran
      split at ran
      rotate_left
      · obtain ⟨_, bad, _⟩ := done_of_bind ran
        cases bad
      rename_i value returned
      have keeps := keep_constant f validated whole constant holds.kept holds.scalar
        translated returned
      have own : d.name.text ∉ front.map (·.name.text) := by
        have distinct := names_of_validate f validated
        rw [whole] at distinct
        exact absent distinct
      have add : ∀ val, f.unit.constants.lookup d.name.text = some val →
          Stands [] d.output value val →
          Loop f.unit (front ++ [d]) ((d.name.text, value) :: s.1) s.2 := by
        intro val held stands
        refine ⟨⟨fun name x found => ?_, fun name x found isConstant => ?_⟩, fun x member => ?_,
          holds.described⟩
        · rw [List.lookup_cons] at found
          rw [List.map_append]
          cases hit : name == d.name.text <;> rw [hit] at found
          · have old := holds.kept.fixed name x found
            exact ⟨old.1, List.mem_append_left _ old.2⟩
          · cases found
            rw [eq_of_beq hit]
            exact ⟨keeps.1, List.mem_append_right _ List.mem_cons_self⟩
        · rw [List.lookup_cons]
          rcases find_snoc front d name x found with old | ⟨_, named, rfl⟩
          · have other : (name == d.name.text) = false := by
              refine beq_eq_false_iff_ne.mpr fun is => own ?_
              have := List.find?_some old
              exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some old,
                (eq_of_beq this).trans is⟩
            rw [other]
            exact holds.kept.known name x old isConstant
          · rw [show (name == x.name.text) = true from beq_iff_eq.mpr named.symm]
            refine ⟨value, val, rfl, ?_, stands⟩
            rw [← named]
            exact held
        · intro isConstant
          rcases List.mem_append.mp member with member | member
          · exact holds.scalar x member isConstant
          · rw [List.mem_singleton.mp member]
            exact output
      split at ran
      · rename_i n
        obtain ⟨v, made, ran⟩ := done_of_bind ran
        cases made
        split at ran
        · rename_i same
          cases ran
          refine ⟨_, rfl, ?_⟩
          cases held : f.unit.constants.lookup d.name.text with
          | none => rw [held] at same; cases same
          | some val =>
            rw [held] at same
            have is : val = .num (n.value []) := by
              cases val with
              | num k => exact congrArg Value.num (eq_of_beq (α := Int) same)
              | _ => cases same
            exact add val held (keeps.2 val is)
        · obtain ⟨_, bad, _⟩ := done_of_bind ran
          cases bad
      · rename_i b
        obtain ⟨v, made, ran⟩ := done_of_bind ran
        cases made
        split at ran
        · rename_i same
          cases ran
          refine ⟨_, rfl, ?_⟩
          cases held : f.unit.constants.lookup d.name.text with
          | none => rw [held] at same; cases same
          | some val =>
            rw [held] at same
            have is : val = .truth (b.eval []) := by
              cases val with
              | truth k => exact congrArg Value.truth (eq_of_beq (α := Bool) same)
              | _ => cases same
            exact add val held (keeps.2 val is)
        · obtain ⟨_, bad, _⟩ := done_of_bind ran
          cases bad
      · obtain ⟨_, bad, _⟩ := done_of_bind ran
        cases bad
    · rename_i function
      have function : d.constant = false := Bool.eq_false_iff.mpr function
      obtain ⟨⟨model, work⟩, described, ran⟩ := done_of_bind ran
      cases ran
      refine ⟨_, rfl, ⟨holds.kept.function function, fun x member isConstant => ?_,
        fun o member => ?_⟩⟩
      · rcases List.mem_append.mp member with member | member
        · exact holds.scalar x member isConstant
        · rw [List.mem_singleton.mp member, function] at isConstant
          cases isConstant
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact holds.described o member
        · exact ⟨front, back, s.1, _, _, model, whole, function, holds.kept, unnamed described, rfl,
            rfl, rfl⟩
  split at h
  · obtain ⟨_, bad, _⟩ := done_of_bind h
    cases bad
  cases h
  exact kept.described

end Pendula.Proof
