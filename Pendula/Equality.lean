import Pendula.EvalLemmas

/-!
The equality of the types of values (`Value`, `Ty`, `TableEntry`) is equality:
`==` answers `true` on two of them exactly when they are equal, so `!=` answers
`true` exactly when they differ.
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

end Pendula.Front
