import Pendula.TranslationConstants
import Pendula.Proof.Reader

/-!
The reader accepts no empty table in a constant (`NoTable`, which `constant_translated` asks
for).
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

end Pendula.Proof
