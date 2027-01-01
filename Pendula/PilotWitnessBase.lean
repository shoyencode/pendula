import Pendula.PilotRel
import Pendula.PilotSoundness

/-!
What the proof of `WitnessLink` shares: the runtime of `pilotUnit`, its
constants, how to open one of its functions, and what a successful `called`
implies.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot.Witness

open Pendula.Front Pendula.Proof.Pilot

/-- The runtime in which the pilot calls its functions. -/
abbrev prt : Runtime := ⟨pilotUnit.program, pilotUnit.constants, !pilotUnit.tables.isEmpty⟩

theorem const_base : List.lookup "KernelNat::Base" pilotUnit.constants = some (.num 1073741824) := by
  rfl
theorem const_atomMin :
    List.lookup "KernelOpcodes::AtomMin" pilotUnit.constants = some (.num (-8192)) := by rfl
theorem const_jumpAnd :
    List.lookup "KernelOpcodes::JumpAnd" pilotUnit.constants = some (.num 3) := by rfl
theorem const_jumpOr :
    List.lookup "KernelOpcodes::JumpOr" pilotUnit.constants = some (.num 8196) := by rfl
theorem const_jumpMax :
    List.lookup "KernelOpcodes::JumpMax" pilotUnit.constants = some (.num 16388) := by rfl

/-- Replace `h : Fn prt name args v` by what the body of that function says. -/
macro "open_fn " h:ident name:str : tactic =>
  `(tactic| (replace $h:ident := Fn.body $h:ident
               (reduced% (pilotUnit.program.find? (fun d => d.name.text == $name))) (by rfl)
             simp [OnDecl, Run, RunList, RunBranch, Bin, List.lookup, const_base, const_atomMin,
               const_jumpAnd, const_jumpOr, const_jumpMax, orderedFields, guard, List.mapM_cons,
               List.mapM_nil, and_assoc, exists_and_left] at $h:ident))

/-- A checked argument is the value that was given. -/
theorem checkArgument_eq {ty : Ty} {value checked : Value}
    (h : checkArgument ty value = .ok checked) : checked = value := by
  unfold checkArgument at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

private theorem mapM_checked :
    ∀ (params : List (Token × Ty)) (args values : List Value), args.length = params.length →
      (params.zip args).mapM (fun p => checkArgument p.1.2 p.2) = .ok values → values = args := by
  intro params
  induction params with
  | nil =>
    intro args values arity h
    cases args with
    | nil => cases h; rfl
    | cons => cases arity
  | cons p params ih =>
    intro args values arity h
    cases args with
    | nil => cases arity
    | cons a args =>
      rw [List.zip_cons_cons, List.mapM_cons] at h
      cases first : checkArgument p.2 a with
      | error e => rw [first] at h; cases h
      | ok x =>
        cases others : (params.zip args).mapM (fun p => checkArgument p.1.2 p.2) with
        | error e => rw [first, others] at h; cases h
        | ok xs =>
          rw [first, others] at h
          cases h
          rw [checkArgument_eq first, ih args xs (by simpa using arity) others]

theorem checkArguments_eq {params : List (Token × Ty)} {args values : List Value}
    (h : checkArguments params args = .ok values) : values = args := by
  unfold checkArguments at h
  split at h
  rotate_left
  · cases h
  rename_i arity
  exact mapM_checked params args values (by simpa using arity) h

/-- A run prepared by `prepareValues` that succeeded is a call of the function on
the values given. -/
theorem prepared_call {entry : String} {fixed : List Value}
    {run : List Value → Nat → Except Issue (Value × Nat)}
    (ready : prepareValues pilotUnit entry fixed = .ok run)
    {args : List Value} {fuel rest : Nat} {v : Value} (ran : run args fuel = .ok (v, rest)) :
    ∃ d, pilotUnit.program.find? (fun d => !d.constant && d.name.text == entry) = some d ∧
      Call prt d (fixed ++ args) v := by
  unfold prepareValues at ready
  split at ready
  rotate_left
  · cases ready
  rename_i d found
  refine ⟨d, found, ?_⟩
  cases first : checkArguments (d.params.take fixed.length) fixed with
  | error e => rw [first] at ready; cases ready
  | ok values =>
    rw [first] at ready
    cases ready
    dsimp only at ran
    cases second : checkArguments (d.params.drop fixed.length) args with
    | error e => rw [second] at ran; cases ran
    | ok others =>
      rw [second] at ran
      cases checkArguments_eq first
      cases checkArguments_eq second
      exact ⟨fuel, d.name, fuel, rest, ran⟩

/-- The private `evaluatedWith` of the pilot, restated so that proofs can open it. -/
def evaluatedWith' (run : Nat → Except Issue (Value × Nat)) : Work Value := do
  (do
    let left ← get
    if left.calls == 0 then throw "PRIMITIVE_CALLS"
    set {left with calls := left.calls - 1} : Work Unit)
  let left ← get
  let fuel := min left.steps maxPilotCallSteps
  if fuel == 0 then throw "PILOT_STEPS"
  match run fuel with
  | .ok (value, remaining) =>
    set {left with steps := left.steps - (fuel - remaining)}
    return value
  | .error issue =>
    if issue.tag == "EVAL_LIMIT" && left.steps < maxPilotCallSteps then throw "PILOT_STEPS"
    throw issue.tag

theorem evaluatedWith_ok {run : Nat → Except Issue (Value × Nat)} {budget left : Budget}
    {v : Value} (h : (evaluatedWith' run).run budget = .ok (v, left)) :
    ∃ fuel rest, run fuel = .ok (v, rest) := by
  unfold evaluatedWith' at h
  obtain ⟨_, _, _, h⟩ := run_bind_ok h
  obtain ⟨left', _, _, h⟩ := run_bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
    exact (run_throw_ok bad).elim
  split at h
  · rename_i value rest ran
    obtain ⟨_, _, _, h⟩ := run_bind_ok h
    obtain ⟨rfl, _⟩ := run_pure_ok h
    exact ⟨_, _, ran⟩
  · split at h
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok h
      exact (run_throw_ok bad).elim
    · exact (run_throw_ok h).elim

/-- A `called` that succeeded is a call of the function of that name. -/
theorem called_fn {entry : String} {args : List Value} {budget left : Budget} {v : Value}
    (same : pilotUnit.program.find? (fun d => !d.constant && d.name.text == entry) =
      pilotUnit.program.find? (fun d => d.name.text == entry))
    (h : (called pilotUnit entry args).run budget = .ok (v, left)) : Fn prt entry args v := by
  obtain ⟨d, fuel, rest, found, ran⟩ := called_ok h
  exact ⟨d, same ▸ found, fuel, d.name, fuel, rest, ran⟩

end Pendula.Proof.Pilot.Witness
