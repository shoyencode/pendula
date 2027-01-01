#!/usr/bin/env bash
# The checks of this project. The gate runs this same script (see conditions.json), so run it before pushing.
set -euo pipefail

# Sourced, not run: it sets "home", the folder of the Lean release that the lines below use. It also moves to
# the repository root, so no "cd" comes before it: a second one would start from the wrong folder.
source "$(dirname "$0")/lean.sh"
export PATH="$home/bin:$PATH"
SECONDS=0

# Steps that take long run beside the others. "start" gives a step a name and a log, "finish" waits for it,
# prints the log and fails the check if the step failed. Each one has its own process group, so that "stop"
# can end it with all its processes when another step fails.
declare -A pids=()
logs=.lake/check-logs
rm -rf "$logs"
mkdir -p "$logs"
start() {
  local name=$1
  shift
  set -m
  "$@" >"$logs/$name.log" 2>&1 &
  pids[$name]=$!
  set +m
}
finish() {
  local code=0
  wait "${pids[$1]}" || code=$?
  cat "$logs/$1.log"
  unset "pids[$1]"
  [[ $code == 0 ]] || { echo "Failed: $1 (exit $code)" >&2; exit 1; }
}
stop() {
  local pid
  for pid in "${pids[@]}"; do
    kill -- "-$pid" 2>/dev/null || true
    wait "$pid" 2>/dev/null || true
  done
  rm -rf "${tmp:-}" # lean.sh set the same trap for its download folder.
}
trap stop EXIT

# The release recipe of DISTRIBUTION.md: package the sources listed in tools/files.txt, install the package into a
# new directory and run "produce" there. It builds its own copy and uses no file that the tests below write, so
# it runs beside them.
release() {
  local sha
  rm -rf .lake/release
  mkdir -p .lake/release
  sha=$(bash tools/bundle.sh pack .lake/release/pendula.tar.gz)
  PENDULA_LEAN_HOME=$home bash tools/bundle.sh install .lake/release/pendula.tar.gz "$sha" .lake/release/full
  (cd .lake/release/full && lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean produce out)
}

# Built before anything runs beside anything else, so that no step reads a file that a build is writing.
lake build --wfail +VerifyPendula

# TestKernelBudget.lean and TestGuardCode.lean are the longest of the steps below. They only write in
# temporary directories, as the other tests do.
start release release
start kernel-budget lake env lean -DwarningAsError=true --run TestKernelBudget.lean
start guard-code lake env lean -DwarningAsError=true TestGuardCode.lean

# The verdicts of realistic programs. It runs the compiled command in processes of its own, so it
# goes beside the tests below too.
start realistic lake env lean -DwarningAsError=true --run TestRealisticPrograms.lean

# The acceptance tests, each by name: a missing file fails the check.
lake env lean -DwarningAsError=true --run TestProof.lean
lake env lean -DwarningAsError=true --run TestTables.lean
lake env lean -DwarningAsError=true --run TestRecords.lean
lake env lean -DwarningAsError=true --run TestReplay.lean
lake env lean -DwarningAsError=true --run TestIntegrity.lean # Needs /usr/bin/ssh-keygen.
lake env lean -DwarningAsError=true --run TestCompiler.lean
lake env lean -DwarningAsError=true --run TestDiagnostics.lean
lake env lean -DwarningAsError=true --run TestTableScaffold.lean
lake env lean -DwarningAsError=true --run TestTransitions.lean
lake env lean -DwarningAsError=true --run TestCertificateNumbers.lean
lake env lean -DwarningAsError=true --run TestClearMessages.lean
lake env lean -DwarningAsError=true --run TestSizeBudgets.lean
lake env lean -DwarningAsError=true --run TestSplitCertificates.lean
lake env lean -DwarningAsError=true --run TestEditorExtension.lean # Needs node.

finish release
finish kernel-budget
finish realistic

# The guards, then K/2. TestGuardCode.lean is waited for first: the files that import Pendula can only be
# trusted once it has checked what Pendula adds to their syntax.
finish guard-code
# It runs the guard once per case, on copies of the library, so it goes beside the steps below.
start guard-private lake env lean -DwarningAsError=true --run TestGuardPrivate.lean
lake env lean -DwarningAsError=true TestGuardStatements.lean
lake env lean -DwarningAsError=true TestAxioms.lean
lake env lean -DwarningAsError=true TestAxiomsPilot.lean
lake env lean -DwarningAsError=true --run TestSplit.lean # After TestGuardCode.lean, as it imports Pendula.
lake env lean -DwarningAsError=true --run TestNoyauNaturels.lean
lake env lean -DwarningAsError=true --run examples-noyau/TestVecteurs.lean
lake env lean -DwarningAsError=true --run examples-noyau/TestIterate.lean
lake env lean -DwarningAsError=true --run TestVectorJson.lean
lake env lean -DwarningAsError=true examples-noyau/KernelLemmas.lean
lake env lean -DwarningAsError=true TestPilotCallLimit.lean
lake env lean -DwarningAsError=true TestPilotReport.lean
lake env lean -DwarningAsError=true TestPilotComparisonVerdict.lean
lake env lean -DwarningAsError=true TestPilotCertNumbers.lean
lake build --wfail pendula-k2

# Runs Lean and requires a line of its output, and that many theorems without any axiom.
expect() {
  local theorems=$1 line=$2 out
  shift 2
  out=$(lake env lean -DElab.async=false -DwarningAsError=true "$@") || { echo "$out"; return 1; }
  echo "$out"
  if [[ $(grep -c 'does not depend on any axioms' <<<"$out") != "$theorems" ]] ||
    grep -q 'depends on axioms' <<<"$out" || ! grep -qF -- "$line" <<<"$out"; then
    echo "Expected '$line' and $theorems theorems without axioms: $*" >&2
    return 1
  fi
}

# The replay of the historical certificate: its README line, alone.
replayed='PENDULA J1a K/1 max-i32 if-ge a b MAX-1 MAX-2 CHECKED axioms=#[] lean=4.37.1 publication=NO'
[[ $(PENDULA_CERT=certificates/maximum.pcert lake env lean -DElab.async=false -DwarningAsError=true Replay.lean) == "$replayed" ]]

# The proofs of the examples, as their README files give them.
olean=.lake/build/lib/lean
expect 1 'does not depend' ProofTransitions.lean
expect 8 '2C MODEL_ONLY' --run examples-invariant/ProofStock.lean
expect 8 'does not depend' -R examples-invariant -o "$olean/ProofStock.olean" examples-invariant/ProofStock.lean
expect 7 '2C K2_DIFFERENTIAL 216 appels' -o "$olean/ProofProjection.olean" examples-invariant/ProofProjection.lean
expect 5 'does not depend' -R examples-sequence -o "$olean/ProofSequence.olean" examples-sequence/ProofSequence.lean
expect 0 '2D SEQ-1 K2_COMPOSED 6 séquences' examples-sequence/TestSequence.lean

# Verify.lean, the official checker's entry point, is in no Lake target: run it on a proof that it must
# accept (exit 0) and on a contract that it must refuse (exit 1).
rm -rf .lake/check
mkdir -p .lake/check
verify() {
  local expected=$1 verdict=$2 sources=$3 certificate=.lake/check/$3.pcert snapshot out code=0
  snapshot=$(.lake/build/bin/pendula snapshot "$sources" .lake/check)
  # "prove" writes the certificate and exits like "verify" does.
  .lake/build/bin/pendula prove "$snapshot" "$certificate" "$sources" >/dev/null || code=$?
  [[ $code == "$expected" ]]
  code=0
  out=$(lake env lean -DwarningAsError=true --run Verify.lean "$snapshot" "$certificate" "$sources") || code=$?
  echo "$out"
  [[ $code == "$expected" ]]
  grep -qF "K/2 strict=$verdict" <<<"$out"
  lake env lean -DwarningAsError=true --run examples-noyau/TestNoyauBranches.lean "$snapshot" "$certificate" "$sources"
}
verify 0 PROVED examples-precise
verify 1 REFUTED examples

finish guard-private
# A step that was started and never waited for could fail unseen.
[[ ${#pids[@]} == 0 ]] || { echo "Not waited for: ${!pids[*]}" >&2; exit 1; }

echo "Tests, proofs and checker done in ${SECONDS}s"
