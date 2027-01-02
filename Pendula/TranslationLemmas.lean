import Pendula.EvalLemmas
import Pendula.TranslationStatement

/-!
Two parts of `Translation` that hold of the ordinary definitions of `Semantics.lean`,
on every assignment: sequencing (`next_run`), and the operators on numbers and
Booleans (`negate_run`, `boolean_run`, `comparison_run`, `arithmetic_run`), but for
`=`, `!=` and `implies`. The file of `Semantics.lean` does not change: its private
definitions are named from here.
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

private theorem ok_bind {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {w w' : σ} {y : β} (h : (a >>= f) w = .ok (y, w')) :
    ∃ x m, a w = .ok (x, m) ∧ f x m = .ok (y, w') := by
  change (a w >>= fun p => f p.1 p.2) = _ at h
  cases r : a w with
  | error e => rw [r] at h; cases h
  | ok p => rw [r] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- Sequencing: on an input where `t` returns `x`, the result is what `k x` gives; on any other
input, it is the exit of `t`. -/
theorem next_run (v : Assignment) (k : Sym → StateT (semantics% Work) (Except String) Flow)
    (t : Flow) : ∀ w w' out, (semantics% next) t k w = .ok (out, w') →
      (∃ x m m' u, t.run v = .returned x ∧ k x m = .ok (u, m') ∧ out.run v = u.run v) ∨
      ((∀ x, t.run v ≠ .returned x) ∧ out.run v = t.run v) := by
  induction t with
  | stop e =>
    intro w w' out h
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := ok_bind h
    cases e with
    | returned x => exact .inl ⟨x, m, w', out, rfl, h, rfl⟩
    | outside => cases h; exact .inr ⟨fun x h => (nomatch h), rfl⟩
    | fault site => cases h; exact .inr ⟨fun x h => (nomatch h), rfl⟩
  | branch g y n yes no =>
    intro w w' out h
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := ok_bind h
    obtain ⟨a, m1, first, h⟩ := ok_bind h
    obtain ⟨b, m2, second, h⟩ := ok_bind h
    cases h
    have l := yes _ _ _ first
    have r := no _ _ _ second
    cases c : g.eval v <;> simp only [Flow.run, c, ite_true, Bool.false_eq_true, ite_false]
    · exact r
    · exact l
  | restrict g y inner =>
    intro w w' out h
    rw [(semantics_unfolded% next)] at h
    obtain ⟨_, m, _, h⟩ := ok_bind h
    obtain ⟨a, m1, first, h⟩ := ok_bind h
    cases h
    have l := inner _ _ _ first
    cases c : g.eval v <;> simp only [Flow.run, c, ite_true, Bool.false_eq_true, ite_false]
    · exact .inr ⟨fun x h => (nomatch h), trivial⟩
    · exact l

/-- `not`: on an input where the operand returns a Boolean, the model returns its negation, as the
evaluator does; on any other input, the result is the exit of the operand. -/
theorem negate_run (v : Assignment) (depth : Nat) (ctx : semantics% Context) (t : Token) (ty : Ty)
    (a : K) (w w' : semantics% Work) (out : Flow)
    (h : (semantics% evaluate) (depth + 1) ctx (.node t ty .negate [a]) w = .ok (out, w')) :
    ∃ inner m m', (semantics% evaluate) depth ctx a m = .ok (inner, m') ∧
      ((∃ f : Formula, inner.run v = .returned (.flag f) ∧
          out.run v = .returned (.flag f.neg) ∧
          ∀ (rt : Runtime) (d : Nat) (locals : Values) (fuel left : Nat),
            (evaluate rt d locals a).run fuel = .ok (.truth (f.eval v), left) →
            (evaluate rt d locals (.node t ty .negate [a])).run (fuel + 1) =
              .ok (.truth (f.neg.eval v), left)) ∨
        ((∀ x, inner.run v ≠ .returned x) ∧ out.run v = inner.run v)) := by
  rw [(semantics_unfolded% evaluate)] at h
  dsimp only at h
  obtain ⟨_, m, _, h⟩ := ok_bind h
  obtain ⟨inner, m', first, h⟩ := ok_bind h
  refine ⟨inner, m, m', first, ?_⟩
  rcases next_run v _ inner _ _ _ h with ⟨x, n, n', u, returns, turned, same⟩ | other
  · refine .inl ?_
    cases x with
    | flag f =>
      cases turned
      refine ⟨f, returns, same, fun rt d locals fuel left ran => ?_⟩
      rw [evaluate.eq_def]
      dsimp only
      have enough : ¬ fuel + 1 < 1 := by omega
      simp only [StateT.run_bind, visit_run, enough, ite_false]
      show ((evaluate rt d locals a).run fuel >>= _) = _
      rw [ran]
      rfl
    | _ => cases turned
  · exact .inr other

/-! ### Numbers -/

theorem Number.value_add (a b : Number) (v : Assignment) :
    (a.add b).value v = a.value v + b.value v := by
  simp only [Number.value, Number.add, Lin.evalAdd, Int.ofNat_eq_natCast]
  omega

theorem Number.value_sub (a b : Number) (v : Assignment) :
    (a.sub b).value v = a.value v - b.value v := by
  simp only [Number.value, Number.sub, Lin.evalAdd, Int.ofNat_eq_natCast]
  omega

theorem Number.eval_le (a b : Number) (v : Assignment) :
    (a.le b).eval v = decide (a.value v ≤ b.value v) := by
  change decide ((a.pos.add b.neg).eval v ≤ (b.pos.add a.neg).eval v) = _
  simp only [Number.value, Lin.evalAdd, Int.ofNat_eq_natCast]
  exact decide_eq_decide.mpr (by omega)

theorem Number.value_const (n : Int) (v : Assignment) : (Number.const n).value v = n := by
  have constant : ∀ k, (Lin.const k).eval v = k := fun _ => rfl
  simp only [Number.value, Number.const, constant, Int.ofNat_eq_natCast]
  omega

theorem Number.eval_inRange (a : Number) (v : Assignment) :
    a.inRange.eval v = fitsI32 (a.value v) := by
  change ((_ && _) : Bool) = _
  rw [Number.eval_le, Number.eval_le, Number.value_const, Number.value_const]
  rfl

/-! ### The operators on numbers and Booleans

On every assignment, what `binary` builds does what the evaluator's `binary` does on the values
that the symbolic operands stand for. Which operator takes which operands is what
`Reader.validate` checks. -/

/-- `and` and `or`. -/
theorem boolean_run (v : Assignment) (ctx : semantics% Context) (t : Token) (ty : Ty)
    (op : String) (known : op = "and" ∨ op = "or") (f g : Formula) (w w' : semantics% Work)
    (out : Flow) (fuel : Nat)
    (h : (semantics% binary) ctx t ty op (.flag f) (.flag g) w = .ok (out, w')) :
    ∃ result, out.run v = .returned (.flag result) ∧
      (binary t ty op (.truth (f.eval v)) (.truth (g.eval v))).run fuel =
        .ok (.truth (result.eval v), fuel) := by
  rw [(semantics_unfolded% binary)] at h
  rcases known with rfl | rfl <;> cases h <;> exact ⟨_, rfl, rfl⟩

/-- The four comparisons of numbers. -/
theorem comparison_run (v : Assignment) (ctx : semantics% Context) (t : Token) (ty : Ty)
    (op : String) (known : op ∈ ["<=", ">=", "<", ">"]) (a b : Number) (w w' : semantics% Work)
    (out : Flow) (fuel : Nat)
    (h : (semantics% binary) ctx t ty op (.num a) (.num b) w = .ok (out, w')) :
    ∃ result, out.run v = .returned (.flag result) ∧
      (binary t ty op (.num (a.value v)) (.num (b.value v))).run fuel =
        .ok (.truth (result.eval v), fuel) := by
  have negated : ∀ f : Formula, f.neg.eval v = !f.eval v := fun _ => rfl
  rw [(semantics_unfolded% binary)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl <;> cases h <;>
    refine ⟨_, rfl, congrArg (fun c => Except.ok (Value.truth c, fuel)) ?_⟩ <;>
    simp only [negated, Number.eval_le, ← decide_not, decide_eq_decide] <;> omega

/-- A sum or a difference, of `I32` or of `Int`: the same number, or a fault where the
evaluator stops with an overflow. -/
theorem arithmetic_run (v : Assignment) (ctx : semantics% Context) (t : Token) (ty : Ty)
    (numeric : ty = .i32 ∨ ty = .math) (op : String) (known : op = "+" ∨ op = "-")
    (a b : Number) (w w' : semantics% Work) (out : Flow) (fuel : Nat)
    (h : (semantics% binary) ctx t ty op (.num a) (.num b) w = .ok (out, w')) :
    (∃ result, out.run v = .returned (.num result) ∧
        (binary t ty op (.num (a.value v)) (.num (b.value v))).run fuel =
          .ok (.num (result.value v), fuel)) ∨
      (∃ site e, out.run v = .fault site ∧
        (binary t ty op (.num (a.value v)) (.num (b.value v))).run fuel = .error e ∧
        e.tag = "OVERFLOW") := by
  rw [(semantics_unfolded% binary)] at h
  -- What the evaluator does with the number that the model computes.
  have evaluated : ∀ (n : Int) (sign : String), fitsI32 n = true ∨ ty = .math →
      ((if ty.isI32 && !fitsI32 n then throw (t.issue "OVERFLOW" s!"{a.value v} {sign} {b.value v}")
        else Pure.pure (Value.num n) : EvalM Value).run fuel) = .ok (.num n, fuel) := by
    rintro n _ (fits | rfl)
    · rw [fits, Bool.not_true, Bool.and_false]
      rfl
    · rfl
  have overflowed : ∀ (n : Int) (sign : String), fitsI32 n = false →
      ∃ e, ((if Ty.i32.isI32 && !fitsI32 n then
            throw (t.issue "OVERFLOW" s!"{a.value v} {sign} {b.value v}")
          else Pure.pure (Value.num n) : EvalM Value).run fuel) = .error e ∧ e.tag = "OVERFLOW" := by
    intro n _ fits
    rw [fits]
    exact ⟨_, rfl, rfl⟩
  rcases numeric with rfl | rfl <;> rcases known with rfl | rfl
  · cases h
    rw [show (if ("+" == "+") = true then a.add b else a.sub b) = a.add b from rfl]
    have same := Number.value_add a b v
    cases fits : (a.add b).inRange.eval v <;> rw [Number.eval_inRange, same] at fits
    · obtain ⟨e, ran, tag⟩ := overflowed _ "+" fits
      refine .inr ⟨?site, e, ?flow, ran, tag⟩
      case flow =>
        change (if (a.add b).inRange.eval v = true then _ else _) = _
        rw [Number.eval_inRange, same, fits]
        rfl
    · refine .inl ⟨a.add b, ?_, same ▸ evaluated _ "+" (.inl fits)⟩
      change (if (a.add b).inRange.eval v = true then _ else _) = _
      rw [Number.eval_inRange, same, fits]
      rfl
  · cases h
    rw [show (if ("-" == "+") = true then a.add b else a.sub b) = a.sub b from rfl]
    have same := Number.value_sub a b v
    cases fits : (a.sub b).inRange.eval v <;> rw [Number.eval_inRange, same] at fits
    · obtain ⟨e, ran, tag⟩ := overflowed _ "-" fits
      refine .inr ⟨?site, e, ?flow, ran, tag⟩
      case flow =>
        change (if (a.sub b).inRange.eval v = true then _ else _) = _
        rw [Number.eval_inRange, same, fits]
        rfl
    · refine .inl ⟨a.sub b, ?_, same ▸ evaluated _ "-" (.inl fits)⟩
      change (if (a.sub b).inRange.eval v = true then _ else _) = _
      rw [Number.eval_inRange, same, fits]
      rfl
  · cases h
    exact .inl ⟨a.add b, rfl, by rw [Number.value_add]; rfl⟩
  · cases h
    exact .inl ⟨a.sub b, rfl, by rw [Number.value_sub]; rfl⟩

end Pendula.Proof
