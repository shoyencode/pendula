import Pendula.EvalLemmas

/-!
What Lean can prove about the way K/2 reads its arguments and compares values.

The lemmas about the reader are the ones `DecisionLink` (in `PilotSoundness`)
needs: `decision unit "strict" [a, b, c, d]` prints four booleans, calls
`runWithFuel`, and only the values that the call reads back reach `Decision.pdl`.
`runWithFuel_bools` gives that call as a call of the evaluator on those values.
-/

set_option autoImplicit false

namespace Pendula.Front

/-! ### Equality on the types of values is equality -/

deriving instance ReflBEq, LawfulBEq for TableEntry

mutual
theorem Value.beq_refl : (a : Value) → Value.beq a a = true
  | .num _ => by simp [Value.beq]
  | .truth _ => by simp [Value.beq]
  | .vector _ => by simp [Value.beq]
  | .failure _ => by simp [Value.beq]
  | .table _ _ => by simp [Value.beq]
  | .record _ fields => by simp [Value.beq, Value.beqFields_refl fields]
  | .success v => by simp [Value.beq, Value.beq_refl v]

theorem Value.beqFields_refl : (a : List (String × Value)) → Value.beqFields a a = true
  | [] => by simp [Value.beqFields]
  | (_, v) :: rest => by
    simp [Value.beqFields, Value.beq_refl v, Value.beqFields_refl rest]
end

instance : LawfulBEq Value where
  eq_of_beq := Value.beq_eq _ _
  rfl := Value.beq_refl _

mutual
theorem Ty.beq_refl : (a : Ty) → Ty.beq a a = true
  | .i32 => rfl
  | .bool => rfl
  | .math => rfl
  | .vector => rfl
  | .record _ fields => by simp [Ty.beq, Ty.beqFields_refl fields]
  | .table _ _ _ => by simp [Ty.beq]
  | .outcome payload _ => by simp [Ty.beq, Ty.beq_refl payload]

theorem Ty.beqFields_refl : (a : List (String × Ty)) → Ty.beqFields a a = true
  | [] => rfl
  | (_, ty) :: rest => by simp [Ty.beqFields, Ty.beq_refl ty, Ty.beqFields_refl rest]
end

mutual
theorem Ty.eq_of_beq : (a b : Ty) → Ty.beq a b = true → a = b
  | .i32, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .bool, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .math, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .vector, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .record _ xs, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [h.1, Ty.eq_of_beqFields xs _ h.2]
  | .table _ _ _, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [h.1.1, h.1.2, h.2]
  | .outcome a _, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Ty.eq_of_beq a _ h.1, h.2]

theorem Ty.eq_of_beqFields : (a b : List (String × Ty)) → Ty.beqFields a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Ty.beqFields]
  | (k, ty) :: xs, b, h => by
    cases b with
    | nil => simp [Ty.beqFields] at h
    | cons head ys =>
      obtain ⟨l, other⟩ := head
      simp [Ty.beqFields] at h
      rw [h.1.1, Ty.eq_of_beq ty other h.1.2, Ty.eq_of_beqFields xs ys h.2]
end

instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq _ _
  rfl := Ty.beq_refl _

/-! ### Reading boolean arguments -/

/-- A printed boolean is read back as itself. -/
theorem readArg_bool (b : Bool) : readArg .bool (toString b) = .ok (.truth b) := by
  cases b <;> rfl

/-- No other text is read as a boolean argument. -/
theorem readArg_bool_ok {s : String} {v : Value} (read : readArg .bool s = .ok v) :
    ∃ b : Bool, s = toString b ∧ v = .truth b := by
  by_cases yes : s = "true"
  · subst yes
    exact ⟨true, rfl, by cases read; rfl⟩
  · by_cases no : s = "false"
    · subst no
      exact ⟨false, rfl, by cases read; rfl⟩
    · have refused : readArg .bool s = .error (Issue.mismatch "ARGUMENT" (toString Ty.bool) s) := by
        have nv : (Ty.bool == Ty.vector) = false := rfl
        have nb : (Ty.bool == Ty.i32) = false := rfl
        simp [readArg, nv, nb, yes, no]
        rfl
      rw [refused] at read
      cases read

/-- As many booleans as the function declares are all read, in order. -/
theorem arguments_bools (d : Decl Ty) (bs : List Bool)
    (types : d.params.map (·.2) = bs.map fun _ => Ty.bool) :
    arguments d (bs.map toString) = .ok (bs.map .truth) := by
  have length : d.params.length = bs.length := by
    simpa using congrArg List.length types
  have each : ∀ (params : List (Token × Ty)) (bs : List Bool) (owner : String),
      params.map (·.2) = bs.map (fun _ => Ty.bool) →
      (params.zip (bs.map toString)).mapM (fun x =>
        (readArg x.1.2 x.2).mapError fun e =>
          if e.tag == "TABLE_LITERAL" then { e with owner := some owner } else e) =
        .ok (bs.map .truth) := by
    intro params
    induction params with
    | nil =>
      intro bs owner types
      cases bs with
      | nil => rfl
      | cons => cases types
    | cons p params ih =>
      intro bs owner types
      cases bs with
      | nil => cases types
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at types
        simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, types.1, readArg_bool,
          ih bs owner types.2]
        rfl
  unfold arguments
  simp only [List.length_map, length, bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact each d.params bs d.name.text types

/--
Calling a function of booleans with printed booleans is calling the evaluator on
those booleans, with the same fuel.
-/
theorem runWithFuel_bools (u : UnitK) (name : String) (d : Decl Ty) (bs : List Bool) (fuel : Nat)
    (found : u.program.find? (fun d => !d.constant && d.name.text == name) = some d)
    (types : d.params.map (·.2) = bs.map fun _ => Ty.bool) :
    u.runWithFuel name (bs.map toString) fuel =
      (invoke ⟨u.program, u.constants, !u.tables.isEmpty⟩ fuel d.name d (bs.map .truth)).run
        fuel := by
  have none : arguments { d with params := d.params.take ([] : List String).length } [] =
      .ok [] := rfl
  have all := arguments_bools d bs types
  unfold UnitK.runWithFuel UnitK.prepareRun
  simp only [found, none]
  simp only [bind, Except.bind, pure, Except.pure, List.length_nil, List.drop_zero,
    List.nil_append, all]

end Pendula.Front
