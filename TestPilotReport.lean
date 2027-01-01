import Lean
import Pendula.PilotReport

/-!
The theorems about the steps around K/2's proven core. Each one is stated here, so
that a weaker statement does not pass, and rests on the three standard axioms only.
-/

open Lean System Pendula.Front Pendula.Snapshot Pendula.Proof Pendula.Proof.Pilot

example : ∀ (f : Frozen) (tasks : List Obligation), obligations f = .ok tasks →
    tasks.map (·.decl.name.text) =
      (f.unit.program.filter (!·.constant)).map (·.name.text) := inventory

example : ∀ unit, Returns loadPilot unit → unit = pilotUnit := pilotLoaded

example : ∀ (pkg cert root : FilePath) (report : Report),
    Returns (verifyWith (preparePilot pilotUnit) pkg cert root) report →
    report.verdict = .proved →
    ∃ tasks, obligations report.current = .ok tasks ∧ ∀ o ∈ tasks, o.model.Strict :=
  pilotVerified

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``inventory, ``pilotLoaded, ``replayWith_current, ``verifyWith_replay,
      ``pilotVerified] do
    let extra := (← collectAxioms name).filter (!allowed.contains ·)
    unless extra.isEmpty do throwError "{name} rests on {extra.toList}"
