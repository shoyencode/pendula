import Pendula.TranslationSim

/-!
A constant's translation, which `obligations` computes once and on no input: what it returns
reads no variable, and its body is typed without the parameters that it does not use.
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "reader_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId))

local elab "reader_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Reader (`Pendula.Proof.Reader ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

local elab "model_private% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Model (`Pendula.Proof ++ n.getId))

local elab "model_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Model (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- The formula reads no variable. -/
def Still : Formula → Prop
  | .lit _ => True
  | .test r => r.lhs.coeff = [] ∧ r.rhs.coeff = []
  | .both a b => Still a ∧ Still b
  | .either a b => Still a ∧ Still b
  | .neg a => Still a

mutual
/-- A number, a Boolean or a record of them, which reads no variable. -/
def Fixed : Sym → Prop
  | .num n => n.pos.coeff = [] ∧ n.neg.coeff = []
  | .flag f => Still f
  | .record _ fields => FixedFields fields
  | _ => False

def FixedFields : List (String × Sym) → Prop
  | [] => True
  | (_, x) :: rest => Fixed x ∧ FixedFields rest
end

theorem Still.eval {f : Formula} (still : Still f) (v w : Assignment) : f.eval v = f.eval w := by
  induction f with
  | lit b => rfl
  | test r =>
    obtain ⟨⟨a, left⟩, ⟨b, right⟩⟩ := r
    simp only [Still] at still
    obtain ⟨rfl, rfl⟩ := still
    rfl
  | both a b left right =>
    simp only [Still] at still
    simp only [Formula.eval, left still.1, right still.2]
  | either a b left right =>
    simp only [Still] at still
    simp only [Formula.eval, left still.1, right still.2]
  | neg a ih =>
    simp only [Still] at still
    simp only [Formula.eval, ih still]

theorem Fixed.value {n : Number} (plain : Fixed (.num n)) (v w : Assignment) :
    n.value v = n.value w := by
  obtain ⟨⟨a, left⟩, ⟨b, right⟩⟩ := n
  simp only [Fixed] at plain
  obtain ⟨rfl, rfl⟩ := plain
  rfl

private theorem still_add {a b : Lin} (left : a.coeff = []) (right : b.coeff = []) :
    (a.add b).coeff = [] := by
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  cases left
  cases right
  rfl

private theorem still_le {a b : Number} (left : Fixed (.num a)) (right : Fixed (.num b)) :
    Still (a.le b) := by
  simp only [Fixed] at left right
  exact ⟨still_add left.1 right.2, still_add right.1 left.2⟩

mutual
private theorem still_same (x y : Sym) (left : Fixed x) (right : Fixed y) : Still (x.same y) := by
  cases x with
  | num a =>
    cases y with
    | num b => simp only [Sym.same, Still]; exact ⟨still_le left right, still_le right left⟩
    | _ => simp only [Sym.same, Still]
  | flag a =>
    cases y with
    | flag b =>
      simp only [Fixed] at left right
      simp only [Sym.same, Still]
      exact ⟨⟨left, right⟩, left, right⟩
    | _ => simp only [Sym.same, Still]
  | record a xs =>
    cases y with
    | record b ys =>
      simp only [Fixed] at left right
      simp only [Sym.same]
      split
      · exact still_fields xs ys left right
      · simp only [Still]
    | _ => simp only [Sym.same, Still]
  | _ => simp only [Fixed] at left

private theorem still_fields (xs ys : List (String × Sym)) (left : FixedFields xs)
    (right : FixedFields ys) : Still ((model_private% sameFields) xs ys) := by
  cases xs with
  | nil => cases ys <;> rw [(model_unfolded% sameFields)] <;> simp only [Still]
  | cons first rest =>
    cases ys with
    | nil => rw [(model_unfolded% sameFields)]; simp only [Still]
    | cons second others =>
      obtain ⟨k, x⟩ := first
      obtain ⟨l, y⟩ := second
      simp only [FixedFields] at left right
      rw [(model_unfolded% sameFields)]
      dsimp only
      split
      · exact ⟨still_same x y left.1 right.1, still_fields rest others left.2 right.2⟩
      · simp only [Still]
end

/-! ### The returned values of a flow -/

/-- Every value that the flow returns satisfies `P`. -/
def Leaves (P : Sym → Prop) : Flow → Prop
  | .stop (.returned x) => P x
  | .stop _ => True
  | .branch _ y n => Leaves P y ∧ Leaves P n
  | .restrict _ y => Leaves P y

/-- The flow returns on some path. -/
def Returns : Flow → Prop
  | .stop (.returned _) => True
  | .stop _ => False
  | .branch _ y n => Returns y ∨ Returns n
  | .restrict _ y => Returns y

def Good (t : Flow) : Prop := Leaves Fixed t ∧ Returns t

private theorem Good.one {x : Sym} (plain : Fixed x) : Good (.stop (.returned x)) :=
  ⟨plain, trivial⟩

private theorem Good.either {g : Formula} {y n : Flow} (yes : Good y) (no : Good n) :
    Good (.branch g y n) :=
  ⟨⟨yes.1, no.1⟩, .inl yes.2⟩

private theorem next_leaves {k : Sym → StateT (semantics% Work) (Except String) Flow} (t : Flow) :
    ∀ w w' out, (semantics% next) t k w = .ok (out, w') → Leaves Fixed t →
      (∀ x m u m', Fixed x → k x m = .ok (u, m') → Good u) →
      (Returns t → Good out ∧ ∃ x m u m', Fixed x ∧ k x m = .ok (u, m')) ∧ Leaves Fixed out := by
  induction t with
  | stop e =>
    intro w w' out h plain after
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := started h
    cases e with
    | returned x =>
      have good := after x m out w' plain h
      exact ⟨fun _ => ⟨good, x, m, out, w', plain, h⟩, good.1⟩
    | outside => cases h; exact ⟨fun h => h.elim, trivial⟩
    | fault site => cases h; exact ⟨fun h => h.elim, trivial⟩
  | branch g y n yes no =>
    intro w w' out h plain after
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨a, m1, first, h⟩ := started h
    obtain ⟨b, m2, second, h⟩ := started h
    cases h
    have l := yes _ _ _ first plain.1 after
    have r := no _ _ _ second plain.2 after
    refine ⟨fun some => ?_, l.2, r.2⟩
    rcases some with some | some
    · have got := l.1 some
      exact ⟨⟨⟨l.2, r.2⟩, .inl got.1.2⟩, got.2⟩
    · have got := r.1 some
      exact ⟨⟨⟨l.2, r.2⟩, .inr got.1.2⟩, got.2⟩
  | restrict g y inner =>
    intro w w' out h plain after
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := started h
    obtain ⟨a, m1, first, h⟩ := started h
    cases h
    have l := inner _ _ _ first plain after
    exact ⟨fun some => ⟨⟨l.2, (l.1 some).1.2⟩, (l.1 some).2⟩, l.2⟩

private theorem next_good {k : Sym → StateT (semantics% Work) (Except String) Flow} {t out : Flow}
    {w w' : semantics% Work} (h : (semantics% next) t k w = .ok (out, w')) (good : Good t)
    (after : ∀ x m u m', Fixed x → k x m = .ok (u, m') → Good u) :
    Good out ∧ ∃ x m u m', Fixed x ∧ k x m = .ok (u, m') :=
  (next_leaves t w w' out h good.1 after).1 good.2

/-! ### Without a table, a constant's translation reads no variable -/

/-- The expression writes no empty table. -/
inductive NoTable : K → Prop
  | node {t : Token} {ty : Ty} {op : Op} {args : List K} :
      (∀ name, op ≠ .tableEmpty name) → (∀ a ∈ args, NoTable a) → NoTable (.node t ty op args)

/-- Every value that the context names is plain. -/
structure FixedContext (ctx : semantics% Context) : Prop where
  locals : ∀ name x, ((semantics% Context.locals) ctx).lookup name = some x → Fixed x
  constants : ∀ name x, ((semantics% Context.constants) ctx).lookup name = some x → Fixed x

/-- `other` gives the same type as `locals` to every name that the context reads from its
locals, and hides none of the constants that it reads. -/
structure Agreeing (ctx : semantics% Context) (locals other : List (String × Ty)) : Prop where
  read : ∀ name, ((semantics% Context.locals) ctx).lookup name ≠ none →
    other.lookup name = locals.lookup name
  constant : ∀ name, ((semantics% Context.locals) ctx).lookup name = none →
    ((semantics% Context.constants) ctx).lookup name ≠ none →
    locals.lookup name = none ∧ other.lookup name = none

private theorem shape_of {s : Signature} {locals other : List (String × Ty)} {ty : Ty} {op : Op}
    {args : List K} (not : ∀ name, op ≠ .ref name) (shape : Shape s locals ty op args) :
    Shape s other ty op args := by
  unfold Shape at shape ⊢
  split at shape <;> first | exact shape | exact (not _ rfl).elim

private abbrev withLocals (ctx : semantics% Context) (locals : List (String × Sym)) :
    semantics% Context :=
  (semantics% Context.mk) ((semantics% Context.program) ctx) ((semantics% Context.constants) ctx)
    ((semantics% Context.decl) ctx) locals ((semantics% Context.clause) ctx)
    ((semantics% Context.tableProfile) ctx)

private def Translated (s : Signature) (depth : Nat) : Prop :=
  ∀ (ctx : semantics% Context) (locals : List (String × Ty)) (expr : K) (w w' : semantics% Work)
    (out : Flow), Typed s locals expr → NoTable expr → FixedContext ctx →
    (semantics% evaluate) depth ctx expr w = .ok (out, w') →
    Good out ∧ ∀ other, Agreeing ctx locals other → Typed s other expr

private theorem arguments_fixed {s : Signature} {ctx : semantics% Context}
    {locals : List (String × Ty)} {k : List Sym → StateT (semantics% Work) (Except String) Flow}
    (context : FixedContext ctx) :
    ∀ (args : List K) (depth : Nat) (seen : List Sym) (w w' : semantics% Work) (out : Flow),
      (∀ d < depth, Translated s d) → (∀ a ∈ args, Typed s locals a ∧ NoTable a) →
      (∀ x ∈ seen, Fixed x) → (semantics% arguments) depth ctx args seen k w = .ok (out, w') →
      (∀ vs m u m', (∀ x ∈ vs, Fixed x) → k vs m = .ok (u, m') → Good u) →
      Good out ∧ (∃ vs m u m', (∀ x ∈ vs, Fixed x) ∧ k vs m = .ok (u, m')) ∧
        ∀ a ∈ args, ∀ other, Agreeing ctx locals other → Typed s other a := by
  intro args
  induction args with
  | nil =>
    intro depth seen w w' out _ _ plain h after
    cases depth with
    | zero => rw [(semantics_unfolded% arguments)] at h; cases h
    | succ depth =>
      rw [(semantics_unfolded% arguments)] at h
      dsimp only at h
      have reversed : ∀ x ∈ seen.reverse, Fixed x := fun x member =>
        plain x (List.mem_reverse.mp member)
      exact ⟨after _ _ _ _ reversed h, ⟨_, _, _, _, reversed, h⟩, fun a member => by cases member⟩
  | cons a rest ih =>
    intro depth seen w w' out translated typed plain h after
    cases depth with
    | zero => rw [(semantics_unfolded% arguments)] at h; cases h
    | succ depth =>
      rw [(semantics_unfolded% arguments)] at h
      dsimp only at h
      obtain ⟨first, m, ran, h⟩ := started h
      have head := typed a List.mem_cons_self
      have one := translated depth (Nat.lt_succ_self _) _ _ _ _ _ _ head.1 head.2 context ran
      have further : ∀ x m u m', Fixed x →
          (semantics% arguments) depth ctx rest (x :: seen) k m = .ok (u, m') →
          Good u ∧ (∃ vs m u m', (∀ x ∈ vs, Fixed x) ∧ k vs m = .ok (u, m')) ∧
            ∀ a ∈ rest, ∀ other, Agreeing ctx locals other → Typed s other a := by
        intro x m u m' value ran
        refine ih depth (x :: seen) _ _ _ (fun d lt => translated d (Nat.lt_succ_of_lt lt))
          (fun b member => typed b (List.mem_cons_of_mem _ member)) (fun y member => ?_) ran after
        rcases List.mem_cons.mp member with rfl | member
        · exact value
        · exact plain y member
      obtain ⟨good, x, m1, u, m2, value, done⟩ := next_good h one.1
        (fun x m u m' value ran => (further x m u m' value ran).1)
      have later := further x m1 u m2 value done
      refine ⟨good, later.2.1, fun b member other agree => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact one.2 other agree
      · exact later.2.2 b member other agree

private theorem fixed_of_lookup {fields : List (String × Sym)} (plain : FixedFields fields)
    {name : String} {x : Sym} (found : fields.lookup name = some x) : Fixed x := by
  induction fields with
  | nil => cases found
  | cons first rest ih =>
    obtain ⟨key, y⟩ := first
    simp only [FixedFields] at plain
    rw [List.lookup_cons] at found
    cases same : name == key <;> rw [same] at found
    · exact ih plain.2 found
    · cases found
      exact plain.1

private theorem fixed_fields {fields : List (String × Sym)} (plain : ∀ p ∈ fields, Fixed p.2) :
    FixedFields fields := by
  induction fields with
  | nil => trivial
  | cons first rest ih =>
    exact ⟨plain first List.mem_cons_self, ih fun p member => plain p (List.mem_cons_of_mem _ member)⟩

private theorem typed_at {s : Signature} {locals : List (String × Ty)} {op : Op} {args : List K}
    (children : ∀ p ∈ args.zipIdx, Typed s (childLocals locals op args p.2) p.1) {a : K}
    {i : Nat} (inside : (a, i) ∈ args.zipIdx) : Typed s (childLocals locals op args i) a :=
  children (a, i) inside

private theorem binary_good {ctx : semantics% Context} {t : Token} {ty : Ty} {op : String}
    {x y : Sym} (left : Fixed x) (right : Fixed y) {w w' : semantics% Work} {out : Flow}
    (h : (semantics% binary) ctx t ty op x y w = .ok (out, w')) : Good out := by
  have flag : ∀ f, Still f → ∀ m u m',
      (pure ((semantics% ret) (.flag f)) : StateT (semantics% Work) (Except String) Flow) m =
        .ok (u, m') → Good u := fun f still m u m' h => by
    cases h
    exact .one still
  rw [(semantics_unfolded% binary)] at h
  split at h
  · dsimp only at h
    have still : Still (if ("=" == "=") = true then x.same y else (x.same y).neg) :=
      still_same x y left right
    split at h
    · obtain ⟨_, m, _, h⟩ := started h
      exact flag _ still _ _ _ h
    · exact flag _ still _ _ _ h
  · dsimp only at h
    have still : Still (if ("!=" == "=") = true then x.same y else (x.same y).neg) :=
      still_same x y left right
    split at h
    · obtain ⟨_, m, _, h⟩ := started h
      exact flag _ still _ _ _ h
    · exact flag _ still _ _ _ h
  · simp only [Fixed] at left right
    exact flag _ (by exact ⟨left, right⟩) _ _ _ h
  · simp only [Fixed] at left right
    exact flag _ (by exact ⟨left, right⟩) _ _ _ h
  · exact flag _ (still_le left right) _ _ _ h
  · exact flag _ (still_le right left) _ _ _ h
  · exact flag _ (by exact still_le right left) _ _ _ h
  · exact flag _ (by exact still_le left right) _ _ _ h
  iterate 2
    have sum : ∀ x y : Number, Fixed (.num x) → Fixed (.num y) →
        Fixed (.num (x.add y)) ∧ Fixed (.num (x.sub y)) := fun x y left right => by
      simp only [Fixed] at left right
      exact ⟨⟨still_add left.1 right.1, still_add left.2 right.2⟩,
        still_add left.1 right.2, still_add left.2 right.1⟩
    dsimp only at h
    split at h
    · cases h
      refine .one ?_
      split
      · exact (sum _ _ left right).1
      · exact (sum _ _ left right).2
    · obtain ⟨failure, m, faulted, h⟩ := started h
      rw [(semantics_unfolded% fault)] at faulted
      cases faulted
      cases h
      refine ⟨⟨?_, trivial⟩, .inl trivial⟩
      show Fixed _
      split
      · exact (sum _ _ left right).1
      · exact (sum _ _ left right).2
  all_goals first
    | (obtain ⟨_, m, _, h⟩ := started h
       cases h)
    | cases h

private theorem no_table {t : Token} {ty : Ty} {op : Op} (reads : ∀ name, op ≠ .tableEmpty name)
    {vs : List Sym} (fixed : ∀ x ∈ vs, Fixed x) {w w' : semantics% Work} {out : Flow}
    (h : (semantics% tableOperation) t ty op vs w = .ok (out, w')) : False := by
  rw [(semantics_unfolded% tableOperation)] at h
  split at h
  · exact reads _ rfl
  · exact (fixed _ List.mem_cons_self).elim
  · exact (fixed _ List.mem_cons_self).elim
  · exact (fixed _ List.mem_cons_self).elim
  · cases h

private theorem mapM_member {α β : Type} {f : α → Option β} (l : List α) (out : List β)
    (h : l.mapM f = some out) : ∀ b ∈ out, ∃ a, f a = some b := by
  induction l generalizing out with
  | nil =>
    cases h
    intro b member
    cases member
  | cons x rest ih =>
    rw [List.mapM_cons] at h
    cases first : f x with
    | none => rw [first] at h; cases h
    | some y =>
      cases others : rest.mapM f with
      | none => rw [first, others] at h; cases h
      | some ys =>
        rw [first, others] at h
        cases h
        intro b member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨x, first⟩
        · exact ih ys others b member

theorem translated_fixed {s : Signature} (calls : s.calls = false)
    (scalar : ∀ payload errors, s.output ≠ .outcome payload errors) (depth : Nat) :
    Translated s depth := by
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro ctx locals expr w w' out typed tables context h
    cases depth with
    | zero => rw [(semantics_unfolded% evaluate)] at h; cases h
    | succ depth =>
      have here := ih depth (Nat.lt_succ_self _)
      obtain ⟨t, ty, op, args⟩ := expr
      cases typed with
      | node shape fine children =>
        cases tables with
        | node empty below =>
          have each : ∀ a ∈ args, NoTable a := below
          rw [(semantics_unfolded% evaluate)] at h
          dsimp only at h
          obtain ⟨_, m, _, h⟩ := started h
          cases op with
          | number n =>
            rcases args with _ | ⟨a, rest⟩
            · dsimp only at h
              cases h
              exact ⟨.one ⟨rfl, rfl⟩, fun other _ => .node shape fine (by simp)⟩
            · exact shape.elim
          | boolean b =>
            rcases args with _ | ⟨a, rest⟩
            · dsimp only at h
              cases h
              exact ⟨.one trivial, fun other _ => .node shape fine (by simp)⟩
            · exact shape.elim
          | ref name =>
            have none_ : args = [] := by
              cases args with
              | nil => rfl
              | cons => exact shape.elim
            subst none_
            dsimp only at h
            cases local_ : ((semantics% Context.locals) ctx).lookup name with
            | some x =>
              rw [local_] at h
              cases h
              refine ⟨.one (context.locals _ _ local_), fun other agree => ?_⟩
              have same := agree.read name (by rw [local_]; exact nofun)
              refine .node ?_ fine (by simp)
              unfold Shape at shape ⊢
              simpa only [same] using shape
            | none =>
              rw [local_] at h
              cases constant : ((semantics% Context.constants) ctx).lookup name with
              | none => rw [constant] at h; cases h
              | some x =>
                rw [constant] at h
                cases h
                refine ⟨.one (context.constants _ _ constant), fun other agree => ?_⟩
                have hidden := agree.constant name local_ (by rw [constant]; exact nofun)
                refine .node ?_ fine (by simp)
                unfold Shape at shape ⊢
                simpa only [hidden.1, hidden.2] using shape
          | call name =>
            obtain ⟨_, _, yes, _⟩ := shape
            rw [calls] at yes
            cases yes
          | success =>
            rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · exact shape.elim
            · obtain ⟨payload, errors, is, output, _⟩ := shape
              exact (scalar payload errors (output ▸ is)).elim
            · exact shape.elim
          | failure reason =>
            rcases args with _ | ⟨a, rest⟩
            · obtain ⟨payload, errors, is, output, _⟩ := shape
              exact (scalar payload errors (output ▸ is)).elim
            · exact shape.elim
          | record name labels =>
            have typed : ∀ a ∈ args, Typed s locals a ∧ NoTable a := fun a member => by
              obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
              have at_ : (a, i) ∈ args.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
                exact ⟨inside, same⟩
              exact ⟨children (a, i) at_, each a member⟩
            cases ty with
            | record declared layout =>
              dsimp only at h
              split at h
              · have built := arguments_fixed context (s := s) args _ [] _ _ _
                  (fun d lt => ih d (Nat.lt_succ_of_lt lt)) typed (fun _ member => absurd member List.not_mem_nil)
                  h (fun vs m u m' fixed ran => by
                    cases found : orderedFields layout labels vs with
                    | none => rw [found] at ran; cases ran
                    | some ordered =>
                      rw [found] at ran
                      cases ran
                      refine .one (fixed_fields fun p member => ?_)
                      simp only [orderedFields, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
                      obtain ⟨_, _, found⟩ := found
                      obtain ⟨q, made⟩ := mapM_member layout ordered found p member
                      cases value : ((labels.map (·.text)).zip vs).lookup q.1 with
                      | none => rw [value] at made; cases made
                      | some x =>
                        rw [value] at made
                        cases made
                        obtain ⟨l₁, l₂, split, _⟩ := List.lookup_eq_some_iff.mp value
                        exact fixed _ (List.of_mem_zip (a := q.1) (b := x) (by rw [split]; simp)).2)
                refine ⟨built.1, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
                  fun p member => ?_⟩
                have inside : p.1 ∈ args := by
                  obtain ⟨a, i⟩ := p
                  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
                exact built.2.2 p.1 inside other agree
              · cases h
            | _ => cases h
          | field name =>
            rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · exact shape.elim
            case cons.cons => exact shape.elim
            dsimp only at h
            obtain ⟨inner, m', ran, h⟩ := started h
            have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context ran
            have built := next_good h one.1 (fun x m u m' fixed ran => by
              cases x with
              | record _ fields =>
                dsimp only at ran
                cases found : fields.lookup name with
                | none => rw [found] at ran; cases ran
                | some y =>
                  rw [found] at ran
                  cases ran
                  simp only [Fixed] at fixed
                  exact .one (fixed_of_lookup fixed found)
              | _ => cases ran)
            refine ⟨built.1, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at member
            subst member
            exact one.2 other agree
          | tableEmpty name => exact (empty name rfl).elim
          | iterate | vectorLiteral | vectorLength | vectorGet | vectorPush | vectorSet =>
            exact (show False from shape).elim
          | tableGet | tableInsert | tableRemove =>
            dsimp only at h
            have typed : ∀ a ∈ args, Typed s locals a ∧ NoTable a := fun a member => by
              obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
              have at_ : (a, i) ∈ args.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
                exact ⟨inside, same⟩
              exact ⟨children (a, i) at_, each a member⟩
            have built := arguments_fixed context (s := s) args _ [] _ _ _
              (fun d lt => ih d (Nat.lt_succ_of_lt lt)) typed (fun _ member => absurd member List.not_mem_nil)
              h (fun vs m u m' fixed ran => (no_table (fun _ is => by cases is) fixed ran).elim)
            obtain ⟨vs, m1, u, m2, fixed, ran⟩ := built.2.1
            exact (no_table (fun _ is => by cases is) fixed ran).elim
          | bind name =>
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
            · exact shape.elim
            · exact shape.elim
            case cons.cons.cons => exact shape.elim
            dsimp only at h
            obtain ⟨inner, m', ran, h⟩ := started h
            have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context ran
            have two : Typed s ((name, a.ty) :: locals) b := children (b, 1) (by simp)
            have body : ∀ x m u m', Fixed x →
                (semantics% evaluate) depth (withLocals ctx ((name, x) ::
                  (semantics% Context.locals) ctx)) b m = .ok (u, m') →
                Good u ∧ ∀ other, Agreeing ctx locals other →
                  Typed s ((name, a.ty) :: other) b := by
              intro x m u m' fixed ran
              have extended : FixedContext (withLocals ctx ((name, x) ::
                  (semantics% Context.locals) ctx)) := by
                refine ⟨fun n y found => ?_, context.constants⟩
                change List.lookup n ((name, x) :: (semantics% Context.locals) ctx) = some y at found
                rw [List.lookup_cons] at found
                cases same : n == name <;> rw [same] at found
                · exact context.locals _ _ found
                · cases found
                  exact fixed
              have got := here _ _ _ _ _ _ two (each b (by simp)) extended ran
              refine ⟨got.1, fun other agree => got.2 _ ?_⟩
              constructor
              · intro n bound
                change List.lookup n ((name, x) :: (semantics% Context.locals) ctx) ≠ none at bound
                rw [List.lookup_cons] at bound
                simp only [List.lookup_cons]
                cases same : n == name <;> rw [same] at bound <;>
                  first | exact agree.read n bound | rfl
              · intro n unbound constant
                change List.lookup n ((name, x) :: (semantics% Context.locals) ctx) = none at unbound
                rw [List.lookup_cons] at unbound
                simp only [List.lookup_cons]
                cases same : n == name <;> rw [same] at unbound
                · exact agree.constant n unbound constant
                · cases unbound
            obtain ⟨good, x, m1, u, m2, fixed, done⟩ :=
              next_good h one.1 (fun x m u m' fixed ran => (body x m u m' fixed ran).1)
            refine ⟨good, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
              or_false] at member
            rcases member with rfl | rfl
            · exact one.2 other agree
            · exact (body x m1 u m2 fixed done).2 other agree
          | branch =>
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
            · exact shape.elim
            · exact shape.elim
            · exact shape.elim
            case cons.cons.cons.cons => exact shape.elim
            dsimp only at h
            obtain ⟨inner, m', ran, h⟩ := started h
            have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context ran
            have two : Typed s locals b := children (b, 1) (by simp)
            have three : Typed s locals c := children (c, 2) (by simp)
            have arms : ∀ x m u m', Fixed x → (do
                  let .flag g := x | throw (t.message "READER_TYPE" "if")
                  return .branch g (← (semantics% evaluate) depth ctx b)
                    (← (semantics% evaluate) depth ctx c) :
                  StateT (semantics% Work) (Except String) Flow) m = .ok (u, m') →
                Good u ∧ ∀ other, Agreeing ctx locals other →
                  Typed s other b ∧ Typed s other c := by
              intro x m u m' _ ran
              cases x with
              | flag g =>
                obtain ⟨left, _, first, ran⟩ := started ran
                obtain ⟨right, _, second, ran⟩ := started ran
                cases ran
                have l := here _ _ _ _ _ _ two (each b (by simp)) context first
                have r := here _ _ _ _ _ _ three (each c (by simp)) context second
                exact ⟨.either l.1 r.1, fun other agree => ⟨l.2 other agree, r.2 other agree⟩⟩
              | _ => cases ran
            obtain ⟨good, x, m1, u, m2, fixed, done⟩ :=
              next_good h one.1 (fun x m u m' fixed ran => (arms x m u m' fixed ran).1)
            refine ⟨good, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            have both := (arms x m1 u m2 fixed done).2 other agree
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
              or_false] at member
            rcases member with rfl | rfl | rfl
            · exact one.2 other agree
            · exact both.1
            · exact both.2
          | negate =>
            rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · exact shape.elim
            case cons.cons => exact shape.elim
            dsimp only at h
            obtain ⟨inner, m', ran, h⟩ := started h
            have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context ran
            have built := next_good h one.1 (fun x m u m' fixed ran => by
              cases x with
              | flag f =>
                cases ran
                simp only [Fixed] at fixed
                exact .one (by exact fixed)
              | _ => cases ran)
            refine ⟨built.1, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at member
            subst member
            exact one.2 other agree
          | widen =>
            rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · exact shape.elim
            case cons.cons => exact shape.elim
            dsimp only at h
            have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context h
            refine ⟨one.1, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at member
            subst member
            exact one.2 other agree
          | binary symbol =>
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
            · exact shape.elim
            · exact shape.elim
            case cons.cons.cons => exact shape.elim
            have two : Typed s locals b := children (b, 1) (by simp)
            have finish : Good out ∧ ((∀ other, Agreeing ctx locals other → Typed s other a) ∧
                ∀ other, Agreeing ctx locals other → Typed s other b) := by
              by_cases implies : symbol = "implies"
              · subst implies
                try dsimp only at h
                obtain ⟨inner, m', ran, h⟩ := started h
                have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp))
                  context ran
                have rest : ∀ x m u m', Fixed x → (do
                      let .flag g := x | throw (t.message "READER_TYPE" "implies")
                      return .branch g (← (semantics% evaluate) depth ctx b)
                        ((semantics% ret) (.flag (.lit true))) :
                      StateT (semantics% Work) (Except String) Flow) m = .ok (u, m') →
                    Good u ∧ ∀ other, Agreeing ctx locals other → Typed s other b := by
                  intro x m u m' _ ran
                  cases x with
                  | flag g =>
                    obtain ⟨right, _, second, ran⟩ := started ran
                    cases ran
                    have r := here _ _ _ _ _ _ two (each b (by simp)) context second
                    exact ⟨.either r.1 (.one trivial), r.2⟩
                  | _ => cases ran
                obtain ⟨good, x, m1, u, m2, fixed, done⟩ :=
                  next_good h one.1 (fun x m u m' fixed ran => (rest x m u m' fixed ran).1)
                exact ⟨good, one.2, (rest x m1 u m2 fixed done).2⟩
              · have turned : ∃ inner m1 m2,
                    (semantics% evaluate) depth ctx a m1 = .ok (inner, m2) ∧
                    (semantics% next) inner (fun x => (semantics% evaluate) depth ctx b >>=
                      fun second => (semantics% next) second
                        (fun y => (semantics% binary) ctx t ty symbol x y)) m2 = .ok (out, w') := by
                  have known : symbol ∈ ["+", "-", "<", ">", "<=", ">=", "and", "or", "=", "!="] := by
                    rcases shape.2 with ⟨sign, _⟩ | ⟨order, _⟩ | ⟨equal, _⟩ | ⟨logic, _⟩
                    all_goals
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
                    · rcases sign with h | h <;> simp [h]
                    · rcases order with h | h | h | h <;> simp [h]
                    · rcases equal with h | h <;> simp [h]
                    · rcases logic with h | h | h
                      · simp [h]
                      · simp [h]
                      · exact (implies h).elim
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
                  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (try dsimp only at h) <;>
                    (obtain ⟨inner, m2, ran, h⟩ := started h
                     exact ⟨inner, _, m2, ran, h⟩)
                obtain ⟨inner, m1, m', ran, h⟩ := turned
                have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp))
                  context ran
                have rest : ∀ x m u m', Fixed x → (do
                      (semantics% next) (← (semantics% evaluate) depth ctx b)
                        fun y => (semantics% binary) ctx t ty symbol x y) m = .ok (u, m') →
                    Good u ∧ ∀ other, Agreeing ctx locals other → Typed s other b := by
                  intro x m u m' fixed ran
                  obtain ⟨second, _, ran', ran⟩ := started ran
                  have r := here _ _ _ _ _ _ two (each b (by simp)) context ran'
                  exact ⟨(next_good ran r.1 (fun y _ _ _ other ran => binary_good fixed other ran)).1,
                    r.2⟩
                obtain ⟨good, x, m1, u, m2, fixed, done⟩ :=
                  next_good h one.1 (fun x m u m' fixed ran => (rest x m u m' fixed ran).1)
                exact ⟨good, one.2, (rest x m1 u m2 fixed done).2⟩
            refine ⟨finish.1, fun other agree => .node (shape_of (fun _ => nofun) shape) fine
              fun p member => ?_⟩
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
              or_false] at member
            rcases member with rfl | rfl
            · exact finish.2.1 other agree
            · exact finish.2.2 other agree
          | cases name errors =>
            rcases args with _ | ⟨a, _ | ⟨b, branches⟩⟩
            · exact shape.elim
            · exact shape.elim
            dsimp only at h
            cases kind : a.ty with
            | outcome payload reasons =>
              rw [kind] at h
              obtain ⟨inner, m', ran, h⟩ := started h
              have one := here _ _ _ _ _ _ (children (a, 0) (by simp)) (each a (by simp)) context ran
              obtain ⟨_, x, m1, u, m2, fixed, done⟩ := next_good h one.1 (fun x m u m' fixed ran => by
                cases x with
                | success => exact (show False from by simp only [Fixed] at fixed).elim
                | failure => exact (show False from by simp only [Fixed] at fixed).elim
                | _ => cases ran)
              cases x with
              | success => simp only [Fixed] at fixed
              | failure => simp only [Fixed] at fixed
              | _ => cases done
            | _ => rw [kind] at h; cases h

/-! ### The reader accepts no empty table in a constant -/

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

private theorem extended {s s' : reader_private% Scope} {id : Token} {ty : Ty}
    (h : (reader_private% extend) s id ty = .ok s') :
    (reader_private% Scope.constant) s' = (reader_private% Scope.constant) s := by
  rw [reader_unfolded% extend] at h
  obtain ⟨_, _, h⟩ := done_of_bind h
  cases h
  rfl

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

/-- Each child of the node is read by the loop that ends the reading, in a scope that is a
constant's too. -/
private theorem children_read (s : reader_private% Scope) (t : Token) (op : Op) (raws : List Raw)
    (args : List K) (u : Unit) (size : raws.length = args.length)
    (constant : (reader_private% Scope.constant) s = true)
    (ih : ∀ a ∈ args, ∀ raw (scope : reader_private% Scope) (u : Unit),
      (reader_private% term) scope raw a = .ok u →
        (reader_private% Scope.constant) scope = true → NoTable a)
    (h : (do
      for _step : pair in (raws.zip args).zipIdx do
        let scope ← match op, args.map Tree.ty, pair.2 with
          | .bind _, a :: _, 1 | .cases .., .outcome a _ :: _, 1 => (reader_private% extend) s t a
          | _, _, _ => pure s
        (reader_private% term) scope pair.1.1 pair.1.2
      : Except String Unit) = .ok u) :
    ∀ a ∈ args, NoTable a := by
  intro a member
  obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
  have at_ : ((raws[i]'(by omega), a), i) ∈ (raws.zip args).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨by simp; omega, by rw [List.getElem_zip]; exact Prod.ext rfl same⟩
  obtain ⟨_, loop, _⟩ := done_of_bind h
  have body := each _ _ _ loop (fun a m r done => by
    split at done
    all_goals
      obtain ⟨_, _, done⟩ := done_of_bind done
      obtain ⟨_, _, done⟩ := done_of_bind done
      cases done
      rfl) _ at_
  split at body
  · obtain ⟨scope, made, body⟩ := done_of_bind body
    obtain ⟨_, ran, _⟩ := done_of_bind body
    exact ih a member _ _ _ ran ((extended made).trans constant)
  · obtain ⟨scope, made, body⟩ := done_of_bind body
    obtain ⟨_, ran, _⟩ := done_of_bind body
    exact ih a member _ _ _ ran ((extended made).trans constant)
  · obtain ⟨scope, made, body⟩ := done_of_bind body
    cases made
    obtain ⟨_, ran, _⟩ := done_of_bind body
    exact ih a member _ _ _ ran constant

theorem noTable_of_term (typed : K) (raw : Raw) (s : reader_private% Scope) (u : Unit)
    (h : (reader_private% term) s raw typed = .ok u)
    (constant : (reader_private% Scope.constant) s = true) : NoTable typed := by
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
      (reader_private% term) scope raw a = .ok u →
        (reader_private% Scope.constant) scope = true → NoTable a :=
    fun a _ raw scope u h constant => noTable_of_term a raw scope u h constant
  have below := fun u loop => children_read s t op children args u size constant ih loop
  split at h
  all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
  case h_13 =>
    obtain ⟨name, _, h⟩ := done_of_bind h
    split at h
    · obtain ⟨_, checked, _⟩ := done_of_bind h
      have bad := ensured checked
      rw [constant] at bad
      cases bad
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_14 =>
    obtain ⟨_, _, h⟩ := done_of_bind h
    split at h
    · obtain ⟨_, _, loop⟩ := done_of_bind h
      exact .node (fun _ k => by cases k) (below _ loop)
    · obtain ⟨_, _, h⟩ := done_of_bind h
      obtain ⟨_, _, loop⟩ := done_of_bind h
      exact .node (fun _ k => by cases k) (below _ loop)
  case h_15 =>
    obtain ⟨_, _, h⟩ := done_of_bind h
    obtain ⟨_, _, loop⟩ := done_of_bind h
    exact .node (fun _ k => by cases k) (below _ loop)
  case h_16 =>
    obtain ⟨_, _, h⟩ := done_of_bind h
    split at h
    · obtain ⟨_, _, h⟩ := done_of_bind h
      obtain ⟨_, _, loop⟩ := done_of_bind h
      exact .node (fun _ k => by cases k) (below _ loop)
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_17 =>
    split at h
    · obtain ⟨_, _, loop⟩ := done_of_bind h
      exact .node (fun _ k => by cases k) (below _ loop)
    · obtain ⟨_, bad, _⟩ := done_of_bind h
      cases bad
  case h_18 =>
    obtain ⟨_, same, h⟩ := done_of_bind h
    split at h
    all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
    case h_1 =>
      split at h
      · split at h
        · obtain ⟨_, _, loop⟩ := done_of_bind h
          exact .node (fun _ k => by cases k) (below _ loop)
        · obtain ⟨_, bad, _⟩ := done_of_bind h
          cases bad
      · obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    case h_2 | h_3 =>
      all_goals
        split at h
        · obtain ⟨_, _, loop⟩ := done_of_bind h
          exact .node (fun _ k => by cases k) (below _ loop)
        · obtain ⟨_, bad, _⟩ := done_of_bind h
          cases bad
    case h_6 =>
      obtain ⟨_, _, h⟩ := done_of_bind h
      split at h
      all_goals try (obtain ⟨_, bad, _⟩ := done_of_bind h; cases bad; done)
      all_goals
        obtain ⟨_, _, loop⟩ := done_of_bind h
        exact .node (fun _ k => by cases k) (below _ loop)
    case h_10 =>
      split at h
      · obtain ⟨_, _, loop⟩ := done_of_bind h
        exact .node (fun _ k => by cases k) (below _ loop)
      all_goals
        obtain ⟨_, bad, _⟩ := done_of_bind h
        cases bad
    all_goals first
      | (obtain ⟨_, _, loop⟩ := done_of_bind h
         exact .node (fun _ k => by cases k) (below _ loop))
      | (split at h
         all_goals first
           | (obtain ⟨_, _, loop⟩ := done_of_bind h
              exact .node (fun _ k => by cases k) (below _ loop))
           | (obtain ⟨_, bad, _⟩ := done_of_bind h
              cases bad))
termination_by sizeOf typed
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_ ∈ args›) (by simp only [Tree.node.sizeOf_spec]; omega)

/-- What `obligations` needs of a constant whose body it translates with no local: the value that
it keeps reads no variable, and the body is typed without the parameters. -/
theorem constant_translated {s : Signature} {ctx : semantics% Context}
    {locals : List (String × Ty)} {body : K} {w w' : semantics% Work} {out : Flow} {depth : Nat}
    (calls : s.calls = false) (scalar : ∀ payload errors, s.output ≠ .outcome payload errors)
    (typed : Typed s locals body) (tables : NoTable body)
    (none_ : (semantics% Context.locals) ctx = [])
    (constants : ∀ name x, ((semantics% Context.constants) ctx).lookup name = some x → Fixed x)
    (apart : ∀ name, ((semantics% Context.constants) ctx).lookup name ≠ none →
      locals.lookup name = none)
    (h : (semantics% evaluate) depth ctx body w = .ok (out, w')) :
    Leaves Fixed out ∧ Typed s [] body := by
  have context : FixedContext ctx :=
    ⟨fun name x found => (by rw [none_] at found; cases found), constants⟩
  have got := translated_fixed calls scalar depth ctx locals body w w' out typed tables context h
  refine ⟨got.1.1, got.2 [] ⟨fun name bound => ?_, fun name _ constant => ⟨apart name constant, rfl⟩⟩⟩
  rw [none_] at bound
  exact (bound rfl).elim

/-- A value that the flow returns on an input satisfies what its returned values all do. -/
theorem Leaves.run {P : Sym → Prop} {t : Flow} (all : Leaves P t) {v : Assignment} {x : Sym}
    (returned : t.run v = .returned x) : P x := by
  induction t with
  | stop e => cases returned; exact all
  | branch g y n yes no =>
    simp only [Flow.run] at returned
    split at returned
    · exact yes all.1 returned
    · exact no all.2 returned
  | restrict g y inside =>
    simp only [Flow.run] at returned
    split at returned
    · exact inside all returned
    · cases returned

end Pendula.Proof
