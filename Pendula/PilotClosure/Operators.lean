import Pendula.PilotClosure.Meaning

/-! What each binary operation of the pilot means, as an equivalence for `simp`. -/

set_option autoImplicit false

namespace Pendula.Front

variable {ty : Ty} {x y v : Value}

theorem applies_and :
    Applies "and" ty x y v ↔ ∃ a b, x = .truth a ∧ y = .truth b ∧ v = .truth (a && b) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_and h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_or :
    Applies "or" ty x y v ↔ ∃ a b, x = .truth a ∧ y = .truth b ∧ v = .truth (a || b) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_or h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_lt :
    Applies "<" ty x y v ↔ ∃ a b, x = .num a ∧ y = .num b ∧ v = .truth (decide (a < b)) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_lt h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_le :
    Applies "<=" ty x y v ↔ ∃ a b, x = .num a ∧ y = .num b ∧ v = .truth (decide (a ≤ b)) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_le h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_gt :
    Applies ">" ty x y v ↔ ∃ a b, x = .num a ∧ y = .num b ∧ v = .truth (decide (a > b)) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_gt h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_ge :
    Applies ">=" ty x y v ↔ ∃ a b, x = .num a ∧ y = .num b ∧ v = .truth (decide (a ≥ b)) := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact binary_ge h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨default, 0, 0, rfl⟩

theorem applies_add (h : Applies "+" ty x y v) :
    ∃ a b, x = .num a ∧ y = .num b ∧ v = .num (a + b) := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨a, b, hx, hy, hv, _⟩ := binary_add h
  exact ⟨a, b, hx, hy, hv⟩

theorem applies_sub (h : Applies "-" ty x y v) :
    ∃ a b, x = .num a ∧ y = .num b ∧ v = .num (a - b) := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨a, b, hx, hy, hv, _⟩ := binary_sub h
  exact ⟨a, b, hx, hy, hv⟩

private theorem equal_number (t : Token) (x : Value) (n : Int) :
    equalValues t x (.num n) = pure (x == .num n) := by
  cases x <;> rfl

theorem applies_equal {n : Int} (h : Applies "=" ty x (.num n) v) : v = .truth (x == .num n) := by
  obtain ⟨t, _, _, h⟩ := h
  exact binary_equal (equal_number t x n) h

theorem applies_differ {n : Int} (h : Applies "!=" ty x (.num n) v) :
    v = .truth (!(x == .num n)) := by
  obtain ⟨t, _, _, h⟩ := h
  exact binary_differ (equal_number t x n) h

end Pendula.Front
