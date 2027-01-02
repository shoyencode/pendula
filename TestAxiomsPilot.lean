import Lean
import Pendula.PilotTheorems
import Pendula.PilotCausePreconditions
import Pendula.PilotCauseTheorems
import Pendula.PilotCauseReport
import Pendula.PilotCauseEmpty
import Pendula.ComparisonCauseEvidence
import Pendula.ComparisonCauseTheorems
import Pendula.TranslationLemmas
import Pendula.TranslationDecls
import Pendula.TranslationFuel
import Pendula.TranslationCoverage
import Pendula.TranslationResults
import Pendula.TranslationCovers
import Pendula.TranslationBacked
import Pendula.TranslationSites
import Pendula.TranslationReduction
import Pendula.TranslationTyped
import Pendula.TranslationSimple
import Pendula.TranslationEquality
import Pendula.TranslationOperators
import Pendula.TranslationCase
import Pendula.TranslationArguments
import Pendula.TranslationTables
import Pendula.TranslationTableUpdates
import Pendula.TranslationClauses
import Pendula.TranslationCall
import Pendula.TranslationInduction
import Pendula.TranslationConstants
import Pendula.TranslationNoTable
import Pendula.TranslationReaderChecked
import Pendula.TranslationLoop
import Pendula.TranslationRoot
import Pendula.TranslationReading
import Pendula.TranslationFaithful

/-!
Guard on the axioms of K/2's theorems. It fails when one of them
is missing, is not a theorem, or rests on an axiom other than the three standard
ones: an added `axiom`, a `sorry` or a `native_decide` all show up as axioms.

The names are written without the check that they exist (one backtick), so that a
missing theorem is reported here with the others.
-/

open Lean

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems : List Name := [
    `Pendula.Proof.Pilot.pilotSound,
    `Pendula.Proof.Pilot.pilotFacts,
    `Pendula.Proof.Pilot.pilotVerdict,
    `Pendula.Proof.Pilot.executionPreconditions,
    `Pendula.Proof.Pilot.postPreconditions,
    `Pendula.Proof.Pilot.functionCauses,
    `Pendula.Proof.Pilot.reportCauses,
    `Pendula.Proof.Pilot.verifyCauses,
    `Pendula.Proof.Pilot.pilotEmptyCauses,
    `Pendula.Proof.Pilot.pilotVerifyEmpty,
    `Pendula.Proof.Comparison.comparedEvidenceCauses,
    `Pendula.Proof.Comparison.comparedFunctionCauses,
    `Pendula.Proof.next_run,
    `Pendula.Proof.negate_run,
    `Pendula.Proof.Number.eval_inRange,
    `Pendula.Proof.boolean_run,
    `Pendula.Proof.comparison_run,
    `Pendula.Proof.arithmetic_run,
    `Pendula.Proof.same_decls,
    `Pendula.Proof.proved_means,
    `Pendula.Proof.readPre_settled,
    `Pendula.Proof.readPost_settled,
    `Pendula.Proof.invoke_settled,
    `Pendula.Proof.read_enc,
    `Pendula.Proof.dflt_matches,
    `Pendula.Proof.read_result,
    `Pendula.Proof.output_matches,
    `Pendula.Proof.plain_obligations,
    `Pendula.Proof.covers,
    `Pendula.Proof.backed,
    `Pendula.Proof.refused_of_notBuilt,
    `Pendula.Proof.translation_of_faithful,
    `Pendula.Proof.typed_of_term,
    `Pendula.Proof.number_sim,
    `Pendula.Proof.boolean_sim,
    `Pendula.Proof.ref_sim,
    `Pendula.Proof.negate_sim,
    `Pendula.Proof.widen_sim,
    `Pendula.Proof.bind_sim,
    `Pendula.Proof.branch_sim,
    `Pendula.Proof.field_sim,
    `Pendula.Proof.success_sim,
    `Pendula.Proof.failure_sim,
    `Pendula.Proof.same_eval,
    `Pendula.Proof.equal_gives,
    `Pendula.Proof.binary_sim,
    `Pendula.Proof.implies_sim,
    `Pendula.Proof.case_sim,
    `Pendula.Proof.arguments_sim,
    `Pendula.Proof.record_sim,
    `Pendula.Proof.empty_sim,
    `Pendula.Proof.get_sim,
    `Pendula.Proof.insert_sim,
    `Pendula.Proof.remove_sim,
    `Pendula.Proof.checkClauses_eq,
    `Pendula.Proof.clauses_sim,
    `Pendula.Proof.call_sim,
    `Pendula.Proof.simulates,
    `Pendula.Proof.constant_translated,
    `Pendula.Proof.noTable_of_term,
    `Pendula.Proof.checked_of_validate,
    `Pendula.Proof.names_of_validate,
    `Pendula.Proof.declared_of_validate,
    `Pendula.Proof.Kept.constants,
    `Pendula.Proof.described_kept,
    `Pendula.Proof.Fixed.value,
    `Pendula.Proof.Still.eval,
    `Pendula.Proof.Leaves.run,
    `Pendula.Proof.root_clauses,
    `Pendula.Proof.implementation_sim,
    `Pendula.Proof.read_stands,
    `Pendula.Proof.read_params,
    `Pendula.Proof.read_candidate,
    `Pendula.Proof.faithful,
    `Pendula.Proof.translation,
    -- Lemmas that K/2 adds to the official checker's `Logic.lean`: not on `main` yet.
    `Pendula.Proof.Formula.checkSingletonColumns,
    `Pendula.Proof.Formula.checkColumns]
  let mut failures : Array String := #[]
  for name in theorems do
    match (← getEnv).find? name with
    | some (.thmInfo _) =>
      let extra := (← collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do failures := failures.push s!"{name} rests on {extra.toList}"
    | some _ => failures := failures.push s!"{name} is not a theorem"
    | none => failures := failures.push s!"{name} is missing"
  unless failures.isEmpty do
    throwError "Axiom guard (K/2):\n{"\n".intercalate failures.toList}"
  logInfo m!"Axiom guard (K/2): {theorems.length} theorems, standard axioms only."
