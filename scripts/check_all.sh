#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Lake 5 uses --wfail to fail builds on warnings.
lake build --wfail
bash scripts/check_hygiene.sh
python scripts/spec_lock.py --check
bash scripts/check_axioms.sh
