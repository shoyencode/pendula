#!/usr/bin/env bash
# Runs every Test*.lean of a changed copy, one line each, the log of a failure next to it.
cd "$1" || exit 1
for t in TestProof TestTables TestRecords TestReplay TestIntegrity TestCompiler TestDiagnostics TestTableScaffold \
  TestTransitions TestCertificateNumbers TestClearMessages; do
  if timeout 500 lake env lean -DwarningAsError=true --run "$t.lean" > "$t.log" 2>&1; then echo "$t pass"
  else echo "$t FAIL $?"; tail -4 "$t.log"; fi
done
