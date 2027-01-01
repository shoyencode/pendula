import Lean
import Pendula.Proof.Model
import Pendula.Proof.Split

/-!
Guard on the axioms of the official checker's theorems. It fails when one of them
is missing, is not a theorem, or rests on an axiom other than the three standard
ones: an added `axiom`, a `sorry` or a `native_decide` all show up as axioms.

The names are written without the check that they exist (one backtick), so that a
missing theorem is reported here with the others.
-/

open Lean

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems : List Name := [
    `Pendula.Proof.Flow.evalQuery,
    `Pendula.Proof.Model.inhabited,
    `Pendula.Proof.Model.correct,
    `Pendula.Proof.Model.defined,
    `Pendula.Proof.Model.unique,
    `Pendula.Proof.Model.strict,
    `Pendula.Proof.Lin.evalAdd,
    `Pendula.Proof.Lin.impossible,
    `Pendula.Proof.Formula.closed,
    `Pendula.Proof.Split.closed]
  let mut failures : Array String := #[]
  for name in theorems do
    match (← getEnv).find? name with
    | some (.thmInfo _) =>
      let extra := (← collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do failures := failures.push s!"{name} rests on {extra.toList}"
    | some _ => failures := failures.push s!"{name} is not a theorem"
    | none => failures := failures.push s!"{name} is missing"
  unless failures.isEmpty do
    throwError "Axiom guard:\n{"\n".intercalate failures.toList}"
  logInfo m!"Axiom guard: {theorems.length} theorems, standard axioms only."
