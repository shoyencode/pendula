import Pendula.TranslationDomain

/-!
No fault site of the translation carries the mark of a model that was not built
(`Obligation.overBudgetSite`), so `notBuilt` only says that the formulas are over the
budget (issue #170).
-/

set_option autoImplicit false

open Lean Elab Term Meta

local elab "semantics% " n:ident : term => do
  mkConstWithLevelParams (mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId))

local elab "semantics_unfolded% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Semantics (`Pendula.Proof ++ n.getId)
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

namespace Pendula.Proof

open Pendula.Front

/-- No site is the mark. -/
def Clean (sites : Array Issue) : Prop := ∀ s ∈ sites, s.tag ≠ Obligation.overBudgetSite.tag

/-- `a` adds no mark to the sites. -/
private def Keeps {α : Type} (a : (semantics% Build) α) : Prop :=
  ∀ w x w', StateT.run a w = .ok (x, w') →
    Clean ((semantics% Work.sites) w) → Clean ((semantics% Work.sites) w')

private theorem keeps_pure {α : Type} (x : α) : Keeps (pure x) := by
  intro w y w' h clean; cases h; exact clean

private theorem keeps_throw {α : Type} (e : String) : Keeps (throw e : (semantics% Build) α) := by
  intro w y w' h; cases h

private theorem keeps_bind {α β : Type} {a : (semantics% Build) α} {f : α → (semantics% Build) β}
    (first : Keeps a) (then_ : ∀ x, Keeps (f x)) : Keeps (a >>= f) := by
  intro w y w' h clean
  obtain ⟨x, m, one, two⟩ := run_of_bind h
  exact then_ x m y w' two (first w x m one clean)

private theorem keeps_lift {α : Type} (r : Except String α) :
    Keeps (liftExcept r : (semantics% Build) α) := by
  intro w y w' h clean
  cases r with
  | error e => cases h
  | ok x => cases h; exact clean

private theorem keeps_step : Keeps (semantics% step) := by
  intro w y w' h clean
  rw [semantics_unfolded% step] at h
  obtain ⟨x, m, got, h⟩ := run_of_bind h
  cases got
  split at h
  · cases h
  · cases h
    exact clean

private theorem keeps_fault (msg : Issue) (other : msg.tag ≠ Obligation.overBudgetSite.tag) :
    Keeps ((semantics% fault) msg) := by
  intro w y w' h clean
  rw [semantics_unfolded% fault] at h
  obtain ⟨x, m, got, h⟩ := run_of_bind h
  cases got
  obtain ⟨_, _, put, h⟩ := run_of_bind h
  cases put
  cases h
  intro s member
  rcases Array.mem_push.mp member with old | rfl
  · exact clean s old
  · exact other

/-- Walks a program of the translation. -/
local macro "keeps" : tactic => `(tactic| repeat' first
  | exact keeps_pure _
  | exact keeps_throw _
  | exact keeps_step
  | exact keeps_lift _
  | assumption
  | refine keeps_bind ?_ (fun _ => ?_)
  | split)

private theorem keeps_countFormula (f : Formula) : Keeps ((semantics% countFormula) f) := by
  induction f <;> rw [semantics_unfolded% countFormula] <;> keeps

private theorem keeps_forIn {α β : Type} (xs : List α) (init : β)
    (f : α → β → (semantics% Build) (ForInStep β)) (each : ∀ x b, Keeps (f x b)) :
    Keeps (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact keeps_pure _
  | cons x rest more =>
    rw [List.forIn_cons]
    refine keeps_bind (each _ _) (fun r => ?_)
    cases r with
    | done b => exact keeps_pure _
    | yield b => exact more b

mutual
private theorem keeps_countValue : (x : Sym) → Keeps ((semantics% countValue) x)
  | .num _ => by rw [semantics_unfolded% countValue]; keeps
  | .failure _ => by rw [semantics_unfolded% countValue]; keeps
  | .flag f => by rw [semantics_unfolded% countValue]; exact keeps_countFormula f
  | .success x => by rw [semantics_unfolded% countValue]; exact keeps_countValue x
  | .record _ fields => by
    rw [semantics_unfolded% countValue]
    exact keeps_bind keeps_step (fun _ => keeps_countFields fields)
  | .table _ _ => by
    rw [semantics_unfolded% countValue]
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact keeps_bind (keeps_forIn _ _ _ (fun _ _ => keeps_bind keeps_step (fun _ => keeps_pure _)))
      (fun _ => keeps_pure _)

private theorem keeps_countFields : (xs : List (String × Sym)) →
    Keeps ((semantics% countValue.countFields) xs)
  | [] => by rw [semantics_unfolded% countValue.countFields]; exact keeps_pure _
  | (_, x) :: rest => by
    rw [semantics_unfolded% countValue.countFields]
    exact keeps_bind keeps_step (fun _ =>
      keeps_bind (keeps_countValue x) (fun _ => keeps_countFields rest))
end

private theorem keeps_countFlow (t : Flow) : Keeps ((semantics% countFlow) t) := by
  induction t with
  | stop out =>
    rw [semantics_unfolded% countFlow]
    refine keeps_bind keeps_step (fun _ => ?_)
    cases out with
    | returned x => exact keeps_countValue x
    | outside => exact keeps_pure _
    | fault _ => exact keeps_pure _
  | branch g y n yes no =>
    rw [semantics_unfolded% countFlow]
    exact keeps_bind keeps_step (fun _ =>
      keeps_bind (keeps_countFormula g) (fun _ => keeps_bind yes (fun _ => no)))
  | restrict g y inner =>
    rw [semantics_unfolded% countFlow]
    exact keeps_bind keeps_step (fun _ => keeps_bind (keeps_countFormula g) (fun _ => inner))

private theorem keeps_next (k : Sym → (semantics% Build) Flow) (after : ∀ x, Keeps (k x))
    (t : Flow) : Keeps ((semantics% next) t k) := by
  induction t with
  | stop out =>
    rw [semantics_unfolded% next]
    refine keeps_bind keeps_step (fun _ => ?_)
    cases out with
    | returned x => exact after x
    | outside => exact keeps_pure _
    | fault _ => exact keeps_pure _
  | branch g y n yes no =>
    rw [semantics_unfolded% next]
    exact keeps_bind keeps_step (fun _ =>
      keeps_bind yes (fun _ => keeps_bind no (fun _ => keeps_pure _)))
  | restrict g y inner =>
    rw [semantics_unfolded% next]
    exact keeps_bind keeps_step (fun _ => keeps_bind inner (fun _ => keeps_pure _))

private theorem keeps_tableBranch (g : Formula) (y n : Flow) :
    Keeps ((semantics% tableBranch) g y n) := by
  rw [semantics_unfolded% tableBranch]
  exact keeps_bind (keeps_countFormula g) (fun _ => keeps_pure _)

private theorem keeps_tableValue (name : String) (contents : SymbolicTable) (success : Bool) :
    Keeps ((semantics% tableValue) name contents success) := by
  rw [semantics_unfolded% tableValue]
  exact keeps_bind (keeps_countValue _) (fun _ => keeps_pure _)

private theorem keeps_tableOperation (t : Token) (ty : Ty) (op : Op) (args : List Sym) :
    Keeps ((semantics% tableOperation) t ty op args) := by
  rw [semantics_unfolded% tableOperation]
  repeat' first
    | exact keeps_pure _
    | exact keeps_throw _
    | exact keeps_tableValue _ _ _
    | exact keeps_tableBranch _ _ _
    | refine keeps_bind ?_ (fun _ => ?_)
    | split

private theorem keeps_binary (ctx : semantics% Context) (t : Token) (ty : Ty) (op : String)
    (x y : Sym) : Keeps ((semantics% binary) ctx t ty op x y) := by
  rw [semantics_unfolded% binary]
  repeat' first
    | exact keeps_pure _
    | exact keeps_throw _
    | exact keeps_countFormula _
    | exact keeps_fault _ (by simp [Token.issue, Obligation.overBudgetSite])
    | refine keeps_bind ?_ (fun _ => ?_)
    | split

private structure Level (n : Nat) : Prop where
  evaluate : ∀ ctx expr, Keeps ((semantics% evaluate) n ctx expr)
  arguments : ∀ ctx args vs k, (∀ xs, Keeps (k xs)) →
    Keeps ((semantics% arguments) n ctx args vs k)
  clauses : ∀ ctx cs site onPass, Keeps onPass →
    Keeps ((semantics% clauses) n ctx cs site onPass)
  implementation : ∀ ctx, Keeps ((semantics% implementation) n ctx)

/-- Walks the recursive functions, one level down. -/
local macro "walk" ih:ident : tactic => `(tactic| repeat' first
  | exact keeps_pure _
  | exact keeps_throw _
  | exact keeps_step
  | exact keeps_tableOperation _ _ _ _
  | exact keeps_binary _ _ _ _ _ _
  | exact ($ih).evaluate _ _
  | exact ($ih).implementation _
  | assumption
  | refine keeps_fault _ ?_
  | refine ($ih).arguments _ _ _ _ (fun _ => ?_)
  | refine ($ih).clauses _ _ _ _ ?_
  | refine keeps_next _ (fun _ => ?_) _
  | refine keeps_bind ?_ (fun _ => ?_)
  | split)

private theorem level (n : Nat) : Level n := by
  induction n with
  | zero =>
    constructor
    · intro ctx expr; rw [semantics_unfolded% evaluate]; exact keeps_throw _
    · intro ctx args vs k _; rw [semantics_unfolded% arguments]; exact keeps_throw _
    · intro ctx cs site onPass _; rw [semantics_unfolded% clauses]; exact keeps_throw _
    · intro ctx; rw [semantics_unfolded% implementation]; exact keeps_throw _
  | succ n ih =>
    constructor
    · intro ctx expr
      rw [semantics_unfolded% evaluate]
      dsimp only
      walk ih
    · intro ctx args vs k after
      rw [semantics_unfolded% arguments]
      dsimp only
      split
      · exact after _
      · walk ih
        exact after _
    · intro ctx cs site onPass pass
      rw [semantics_unfolded% clauses]
      dsimp only
      walk ih
      all_goals
        unfold Issue.breach Obligation.overBudgetSite
        dsimp only
        split <;> decide
    · intro ctx
      rw [semantics_unfolded% implementation]
      dsimp only
      walk ih

private theorem keeps_describe (ctx : semantics% Context) : Keeps ((semantics% describe) ctx) := by
  have all := level (semantics% maxDepth)
  rw [semantics_unfolded% describe]
  repeat' first
    | exact keeps_pure _
    | exact keeps_lift _
    | exact keeps_countFlow _
    | exact all.implementation _
    | refine all.clauses _ _ _ _ ?_
    | refine keeps_next _ (fun _ => ?_) _
    | refine keeps_forIn _ _ _ (fun _ _ => ?_)
    | refine keeps_bind ?_ (fun _ => ?_)
    | split

/-- A function whose model was not built has the refused one. -/
theorem refused_of_notBuilt (f : Snapshot.Frozen) (tasks : List Obligation)
    (h : obligations f = .ok tasks) : ∀ o ∈ tasks, o.notBuilt = true → o.model = .refused := by
  intro o member open_
  obtain ⟨ctx, w, w', model, ran, _, kept, sites, empty⟩ := described f tasks h o member
  cases fits : model.fits with
  | false => rw [kept]; unfold Model.budgeted; rw [fits]; rfl
  | true =>
    rw [fits] at sites
    have clean : Clean ((semantics% Work.sites) w') :=
      keeps_describe ctx w model w' ran (by rw [empty]; intro s member; simp at member)
    unfold Obligation.notBuilt at open_
    rw [sites] at open_
    obtain ⟨s, found, same⟩ := Array.any_eq_true'.mp open_
    exact absurd (by simpa using same) (clean s found)

end Pendula.Proof
