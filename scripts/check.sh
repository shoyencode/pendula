#!/usr/bin/env bash
# The checks of this project. The gate runs this same script (see conditions.json), so run it before pushing.
set -euo pipefail
cd "$(dirname "$0")/.."

bash scripts/lean.sh

# The axiom guard, after the build that it reads. TestAxiomsPilot.lean is K/2's part.
lake="${XDG_CACHE_HOME:-$HOME/.cache}/pendula-lean/$(sed -n 's/^sha256=//p' scripts/lean.sh)/bin/lake"
"$lake" env lean -DwarningAsError=true TestAxioms.lean
"$lake" env lean -DwarningAsError=true TestAxiomsPilot.lean

# The findings of K/2's counter-review that are settled.
"$lake" env lean -DwarningAsError=true TestPilotCallLimit.lean
"$lake" env lean -DwarningAsError=true TestPilotReport.lean
"$lake" env lean -DwarningAsError=true TestPilotComparisonVerdict.lean
"$lake" env lean -DwarningAsError=true TestPilotCertNumbers.lean
"$lake" env lean -DwarningAsError=true TestPilotCertExponents.lean

# K/2's command also builds as a native program.
"$lake" build --wfail pendula-k2
