import Pendula.PilotWitnessRun

/-!
The code that the pilot compiles from a formula: run by the machine, with each
atom answered by its row, it ends with the value of the formula.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-- The private `compileFormula` of the pilot, restated. -/
def compileFormula' (depth : Nat) (atoms : Array Row) (f : Formula) :
    Work (List Int × Array Row) := fun budget =>
  if depth == 0 then .error "FORMULA_DEPTH"
  else do
    let (_, remaining) ← (do
      let left ← get
      if left.calls == 0 then throw "PRIMITIVE_CALLS"
      set {left with calls := left.calls - 1} : Work Unit).run budget
    match f with
    | .lit b => .ok (([if b then 1 else 0], atoms), remaining)
    | .test r =>
      if atoms.size < maxVectorItems then .ok (([-1 - Int.ofNat atoms.size], atoms.push r), remaining)
      else .error "VECTOR_LIMIT"
    | .neg a =>
      let ((code, next), left) ← (compileFormula' (depth - 1) atoms a).run remaining
      if code.length < maxVectorItems then .ok ((code ++ [2], next), left)
      else .error "VECTOR_LIMIT"
    | .both a b | .either a b =>
      let ((lhs, middle), afterLeft) ← (compileFormula' (depth - 1) atoms a).run remaining
      let ((rhs, next), afterRight) ← (compileFormula' (depth - 1) middle b).run afterLeft
      let opcode := match f with | .both .. => 3 | _ => 8196
      if lhs.length + rhs.length + 1 ≤ maxVectorItems then
        .ok ((lhs ++ [opcode + Int.ofNat rhs.length + 1] ++ rhs, next), afterRight)
      else .error "VECTOR_LIMIT"

open Lean Elab Term in
/-- A private definition of `Proof/Pilot.lean`, to state that a restatement is equal to it. -/
elab "pilot_private% " n:ident : term => do
  mkConstWithLevelParams
    (mkPrivateNameCore `Pendula.Proof.Pilot (`Pendula.Proof.Pilot ++ n.getId))

open Lean Elab Term in
elab "pilot_unfold% " n:ident : term => do
  let name := mkPrivateNameCore `Pendula.Proof.Pilot (`Pendula.Proof.Pilot ++ n.getId)
  let some equation ← Meta.getUnfoldEqnFor? name (nonRec := true) | throwError "no equation"
  mkConstWithLevelParams equation

theorem compileFormula_eq (f : Formula) (depth : Nat) (atoms : Array Row) :
    (pilot_private% compileFormula) depth atoms f = compileFormula' depth atoms f := by
  induction f generalizing depth atoms with
  | lit b => rfl
  | test r => rfl
  | neg a ih =>
    funext budget
    rw [(pilot_unfold% compileFormula), compileFormula']
    simp only [ih]
    · rfl
    · intro _ _ same; cases same
  | both a b iha ihb =>
    funext budget
    rw [(pilot_unfold% compileFormula), compileFormula']
    simp only [iha, ihb]
    rfl
  | either a b iha ihb =>
    funext budget
    rw [(pilot_unfold% compileFormula), compileFormula']
    simp only [iha, ihb]
    · rfl
    · intro _ _ same; cases same

/-- `checkShaped` of the pilot, restated with the helpers that are visible here. -/
def checkShaped' (unit : UnitK) (f : Formula) (values : Assignment) : Work Bool :=
  let atom := fun (row : Row) => do
    le unit (← evalLin unit row.lhs values) (← evalLin unit row.rhs values)
  if (circuitRoom 4096 maxVectorItems f).isNone then
    walkFormula atom f
  else do
    let (code, atoms) ← compileFormula' 4096 #[] f
    runCircuit unit code fun i => do
      let some row := atoms[i]? | throw "CIRCUIT_SHAPE"
      atom row

/-- `checkWitness` of the pilot, restated in the same way. -/
def checkWitness' (unit : UnitK) (f : Formula) (width : Nat) (values : Assignment) :
    Work Bool := do
  unless witnessShape width values do throw "WITNESS_SHAPE"
  checkShaped' unit f values

theorem checkWitness_eq (unit : UnitK) (f : Formula) (width : Nat) (values : Assignment) :
    checkWitness unit f width values = checkWitness' unit f width values := by
  unfold checkWitness checkWitness' checkShaped checkShaped'
  simp only [compileFormula_eq]
  rfl

/-! ### The code of a formula -/

private theorem at_position {C : Array Int} {pre rest : List Int} {op : Int}
    (shape : C.toList = pre ++ op :: rest) :
    (0 : Int) ≤ pre.length ∧ (pre.length : Int) ≠ C.size ∧
      C[(pre.length : Int).toNat]? = some op ∧ (C.size : Int) = pre.length + 1 + rest.length := by
  have size : C.size = pre.length + 1 + rest.length := by
    rw [← Array.length_toList, shape]
    simp
    omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [← Array.getElem?_toList, shape]
  simp

/-- A jump: taken when the register has the value that decides the operator. -/
private theorem next_jump {C : Array Int} {ans : Nat → Bool} {pre skipped post : List Int}
    {op : Int} {value : Bool}
    (shape : C.toList = pre ++ op :: (skipped ++ post))
    (kind : (op = 3 + skipped.length + 1 ∨ op = 8196 + skipped.length + 1))
    (short : skipped.length ≤ 8191) :
    next C ans (pre.length, bit value) =
      some (if (op < 8196 ∧ value = false) ∨ (8196 ≤ op ∧ value = true)
        then ((pre.length : Int) + 1 + skipped.length, bit value)
        else ((pre.length : Int) + 1, -1)) := by
  obtain ⟨low, full, found, size⟩ := at_position shape
  have positive : ¬ op < 0 := by omega
  have inside : ¬ ((pre.length : Int) < 0 ∨ (pre.length : Int) = C.size ∨ (0 : Int) ≤ -1) := by
    omega
  have destination : (if op < 8196 then (pre.length : Int) + (op - 3)
      else (pre.length : Int) + (op - 8196)) = (pre.length : Int) + 1 + skipped.length := by
    split <;> omega
  have size : (C.size : Int) = pre.length + 1 + skipped.length + post.length := by
    rw [List.length_append] at size
    omega
  have register : bit value = 0 ∧ value = false ∨ bit value = 1 ∧ value = true := by
    cases value
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have stepped : step C (pre.length, bit value, -1) =
      if (op < 8196 ∧ value = false) ∨ (8196 ≤ op ∧ value = true)
      then ((pre.length : Int) + 1 + skipped.length, bit value, -1)
      else ((pre.length : Int) + 1, -1, -1) := by
    have same : (op < 8196 ∧ bit value = 0 ∨ 8196 ≤ op ∧ bit value = 1) ↔
        (op < 8196 ∧ value = false ∨ 8196 ≤ op ∧ value = true) := by
      rcases register with ⟨_, b⟩ | ⟨_, b⟩ <;> simp [b, bit]
    have notEmpty : bit value ≠ -1 := by omega
    have inRange : ¬ ((pre.length : Int) + 1 + skipped.length ≤ pre.length ∨
        (C.size : Int) < (pre.length : Int) + 1 + skipped.length) := by omega
    unfold step
    dsimp only
    rw [ite_eq_right inside, found]
    dsimp only
    rw [ite_eq_right positive, ite_eq_right (by omega : ¬ op < 2), ite_eq_right notEmpty,
      ite_eq_right (by omega : ¬ op = 2), ite_eq_right (by omega : ¬ 16388 < op), destination,
      ite_eq_right inRange]
    simp only [same]
  rw [next_at low full found, ite_eq_right positive, stepped]
  split
  · exact ite_eq_right (by omega)
  · exact ite_eq_right (by omega)

/-- A literal instruction puts its own value in the empty register. -/
private theorem next_literal {C : Array Int} {ans : Nat → Bool} {pc op : Int} (low : 0 ≤ pc)
    (full : pc ≠ C.size) (found : C[pc.toNat]? = some op) (from_ : 0 ≤ op) (to : op < 2) :
    next C ans (pc, -1) = some (pc + 1, op) := by
  have inside : ¬ (pc < 0 ∨ pc = C.size ∨ (0 : Int) ≤ -1) := by omega
  have stepped : step C (pc, -1, -1) = (pc + 1, op, -1) := by
    unfold step
    dsimp only
    rw [ite_eq_right inside, found]
    dsimp only
    rw [ite_eq_right (by omega : ¬ op < 0), ite_eq_left to,
      ite_eq_right (by decide : ¬ (-1 : Int) ≠ -1)]
  rw [next_at low full found, ite_eq_right (by omega : ¬ op < 0), stepped,
    ite_eq_right (by omega : ¬ pc + 1 < 0)]

/-- What the machine does on the code of `f`, placed anywhere in `C`. -/
def Computes (code : List Int) (atoms : Array Row) (v : Assignment) (value : Bool) : Prop :=
  ∀ (C : Array Int) (pre post : List Int) (ans : Nat → Bool), C.toList = pre ++ code ++ post →
    (∀ i row, atoms[i]? = some row → ans i = decide (row.lhs.eval v ≤ row.rhs.eval v)) →
    Reach C ans (pre.length, -1) ((pre.length : Int) + code.length, bit value)

private theorem computes_binary {lhs rhs : List Int} {atoms : Array Row} {v : Assignment}
    {a b result : Bool} {op : Int}
    (left : Computes lhs atoms v a) (right : Computes rhs atoms v b)
    (kind : (op = 3 + rhs.length + 1 ∧ result = (a && b)) ∨
      (op = 8196 + rhs.length + 1 ∧ result = (a || b)))
    (short : rhs.length ≤ 8191) :
    Computes (lhs ++ [op] ++ rhs) atoms v result := by
  intro C pre post ans shape agree
  have first := left C pre (op :: (rhs ++ post)) ans (by simpa using shape) agree
  have middle : C.toList = (pre ++ lhs) ++ op :: (rhs ++ post) := by simpa using shape
  have jump := next_jump (ans := ans) (value := a) middle
    (kind.elim (fun k => .inl k.1) (fun k => .inr k.1)) short
  have at_jump : (pre.length : Int) + lhs.length = ((pre ++ lhs).length : Int) := by simp
  rw [at_jump] at first
  have finish : (pre.length : Int) + (lhs ++ [op] ++ rhs).length =
      ((pre ++ lhs).length : Int) + 1 + rhs.length := by
    simp
    omega
  rw [finish]
  by_cases taken : (op < 8196 ∧ a = false) ∨ (8196 ≤ op ∧ a = true)
  · rw [ite_eq_left taken] at jump
    have same : result = a := by
      rcases kind with ⟨k, r⟩ | ⟨k, r⟩ <;> rcases taken with ⟨t, v⟩ | ⟨t, v⟩ <;>
        first | (exfalso; omega) | simp [r, v]
    rw [same]
    exact .move first jump
  · rw [ite_eq_right taken] at jump
    have same : result = b := by
      rcases kind with ⟨k, r⟩ | ⟨k, r⟩ <;> cases a <;>
        first | (simp [r]; done) | (exfalso; apply taken; simp; omega)
    rw [same]
    have second := right C (pre ++ lhs ++ [op]) post ans (by simpa using shape) agree
    have start : ((pre ++ lhs ++ [op]).length : Int) = ((pre ++ lhs).length : Int) + 1 := by
      simp
      omega
    rw [start] at second
    exact (Reach.move first jump).trans second

theorem Computes.more {code : List Int} {atoms more : Array Row} {v : Assignment} {value : Bool}
    (h : Computes code atoms v value) (extends_ : ∃ suffix, more.toList = atoms.toList ++ suffix) :
    Computes code more v value := by
  intro C pre post ans shape agree
  refine h C pre post ans shape fun i row found => agree i row ?_
  obtain ⟨suffix, eq⟩ := extends_
  rw [← Array.getElem?_toList] at found ⊢
  obtain ⟨less, _⟩ := List.getElem?_eq_some_iff.mp found
  rw [eq, List.getElem?_append_left less]
  exact found

private theorem except_bind_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {out : β}
    (h : (a >>= f) = .ok out) : ∃ x, a = .ok x ∧ f x = .ok out := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

set_option hygiene false in
local macro "open_compile " h:ident : tactic =>
  `(tactic| (simp only [StateT.run, compileFormula'] at $h:ident
             split at $h:ident <;> try contradiction
             obtain ⟨⟨_, rest⟩, _, $h:ident⟩ := except_bind_ok $h:ident
             dsimp only at $h:ident))

theorem compiled (v : Assignment) (f : Formula) (depth : Nat) (atoms : Array Row)
    (budget left : Budget) (code : List Int) (out : Array Row)
    (h : (compileFormula' depth atoms f).run budget = .ok ((code, out), left))
    (room : atoms.size ≤ 8192) :
    code.length ≤ 8192 ∧ out.size ≤ 8192 ∧ (∃ suffix, out.toList = atoms.toList ++ suffix) ∧
      Computes code out v (f.eval v) := by
  induction f generalizing depth atoms budget left code out with
  | lit b =>
    open_compile h
    cases h
    refine ⟨by simp, room, ⟨[], by simp⟩, fun C pre post ans shape agree => ?_⟩
    have shape' : C.toList = pre ++ (if b then (1 : Int) else 0) :: post := by simpa using shape
    obtain ⟨low, full, found, _⟩ := at_position shape'
    refine .move .start ?_
    cases b
    · rw [next_literal low full found (by decide) (by decide)]
      rfl
    · rw [next_literal low full found (by decide) (by decide)]
      rfl
  | test r =>
    open_compile h
    split at h
    rotate_left
    · cases h
    rename_i space
    have space : atoms.size < 8192 := space
    cases h
    refine ⟨by simp, by simp; omega, ⟨[r], by simp⟩, fun C pre post ans shape agree => ?_⟩
    have shape' : C.toList = pre ++ (-1 - Int.ofNat atoms.size) :: post := by simpa using shape
    obtain ⟨low, full, found, _⟩ := at_position shape'
    refine .move .start ?_
    have negative : -1 - Int.ofNat atoms.size < 0 := by
      show -1 - (atoms.size : Int) < 0
      omega
    have valid : ¬ ((-1 : Int) ≠ -1 ∨ -1 - Int.ofNat atoms.size < -8192) := by
      show ¬ ((-1 : Int) ≠ -1 ∨ -1 - (atoms.size : Int) < -8192)
      omega
    have index : (-1 - (-1 - Int.ofNat atoms.size)).toNat = atoms.size := by
      show (-1 - (-1 - (atoms.size : Int))).toNat = atoms.size
      omega
    rw [next_at low full found, ite_eq_left negative, ite_eq_right valid, index,
      agree atoms.size r (by simp)]
    rfl
  | neg a ih =>
    open_compile h
    cases done : compileFormula' (depth - 1) atoms a rest with
    | error e => simp [done, Bind.bind, Except.bind] at h
    | ok triple =>
      obtain ⟨⟨inner, result⟩, after⟩ := triple
      simp only [done, Bind.bind, Except.bind] at h
      split at h
      rotate_left
      · cases h
      rename_i space
      have space : inner.length < 8192 := space
      cases h
      obtain ⟨_, rows, grows, computes⟩ := ih _ _ _ _ _ _ done room
      refine ⟨by simp; omega, rows, grows, fun C pre post ans shape agree => ?_⟩
      have first := computes C pre (2 :: post) ans (by simpa using shape) agree
      have middle : C.toList = (pre ++ inner) ++ 2 :: post := by simpa using shape
      obtain ⟨low, full, found, size⟩ := at_position middle
      have at_end : (pre.length : Int) + inner.length = ((pre ++ inner).length : Int) := by simp
      rw [at_end] at first
      have finish : (pre.length : Int) + (inner ++ [2]).length =
          ((pre ++ inner).length : Int) + 1 := by
        simp
        omega
      rw [finish]
      refine .move first ?_
      have inside : ¬ (((pre ++ inner).length : Int) < 0 ∨
          ((pre ++ inner).length : Int) = C.size ∨ (0 : Int) ≤ -1) := by omega
      have register : bit (a.eval v) ≠ -1 ∧ 1 - bit (a.eval v) = bit (!a.eval v) := by
        cases a.eval v <;> decide
      have stepped : step C ((pre ++ inner).length, bit (a.eval v), -1) =
          (((pre ++ inner).length : Int) + 1, bit (!a.eval v), -1) := by
        unfold step
        dsimp only
        rw [ite_eq_right inside, found]
        dsimp only
        rw [ite_eq_right (by decide : ¬ (2 : Int) < 0), ite_eq_right (by decide : ¬ (2 : Int) < 2),
          ite_eq_right register.1, ite_eq_left rfl, register.2]
      rw [next_at low full found, ite_eq_right (by decide : ¬ (2 : Int) < 0), stepped,
        ite_eq_right (by omega : ¬ ((pre ++ inner).length : Int) + 1 < 0)]
      rfl
  | both a b iha ihb =>
    open_compile h
    cases first : compileFormula' (depth - 1) atoms a rest with
    | error e => simp [first, Bind.bind, Except.bind] at h
    | ok triple =>
      obtain ⟨⟨lhs, middle⟩, afterLeft⟩ := triple
      cases second : compileFormula' (depth - 1) middle b afterLeft with
      | error e => simp [first, second, Bind.bind, Except.bind] at h
      | ok triple =>
        obtain ⟨⟨rhs, result⟩, afterRight⟩ := triple
        simp only [first, second, Bind.bind, Except.bind] at h
        split at h
        rotate_left
        · cases h
        rename_i space
        have space : lhs.length + rhs.length + 1 ≤ 8192 := space
        cases h
        obtain ⟨_, rowsA, ⟨moreA, growsA⟩, computesA⟩ := iha _ _ _ _ _ _ first room
        obtain ⟨_, rowsB, ⟨moreB, growsB⟩, computesB⟩ := ihb _ _ _ _ _ _ second rowsA
        refine ⟨by simp; omega, rowsB, ⟨moreA ++ moreB, by simp [growsB, growsA]⟩, ?_⟩
        refine computes_binary (computesA.more ⟨moreB, growsB⟩) computesB ?_ (by omega)
        exact .inl ⟨rfl, rfl⟩
  | either a b iha ihb =>
    open_compile h
    cases first : compileFormula' (depth - 1) atoms a rest with
    | error e => simp [first, Bind.bind, Except.bind] at h
    | ok triple =>
      obtain ⟨⟨lhs, middle⟩, afterLeft⟩ := triple
      cases second : compileFormula' (depth - 1) middle b afterLeft with
      | error e => simp [first, second, Bind.bind, Except.bind] at h
      | ok triple =>
        obtain ⟨⟨rhs, result⟩, afterRight⟩ := triple
        simp only [first, second, Bind.bind, Except.bind] at h
        split at h
        rotate_left
        · cases h
        rename_i space
        have space : lhs.length + rhs.length + 1 ≤ 8192 := space
        cases h
        obtain ⟨_, rowsA, ⟨moreA, growsA⟩, computesA⟩ := iha _ _ _ _ _ _ first room
        obtain ⟨_, rowsB, ⟨moreB, growsB⟩, computesB⟩ := ihb _ _ _ _ _ _ second rowsA
        refine ⟨by simp; omega, rowsB, ⟨moreA ++ moreB, by simp [growsB, growsA]⟩, ?_⟩
        refine computes_binary (computesA.more ⟨moreB, growsB⟩) computesB ?_ (by omega)
        exact .inr ⟨rfl, rfl⟩

end Pendula.Proof.Pilot.Witness
