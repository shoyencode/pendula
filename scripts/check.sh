#!/usr/bin/env bash
# The checks of this project. The gate runs this same script (see conditions.json), so run it before pushing.
set -euo pipefail
cd "$(dirname "$0")/.."

bash scripts/lean.sh
