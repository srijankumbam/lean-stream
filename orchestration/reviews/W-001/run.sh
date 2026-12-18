#!/usr/bin/env bash
# Run W-001 sanity experiments. Usage: bash orchestration/reviews/W-001/run.sh [Exp1_BeatMap ...]
# Each experiment body is appended to Sim.lean (shared simulator + imports) and checked with `lake env lean`.
# Scratch only: not part of the library, not run by scripts/check_all.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../../.."
exps=("$@")
if [[ ${#exps[@]} -eq 0 ]]; then
    exps=(Exp1_BeatMap Exp2_Arbiter Exp3_Credit Exp4_FifoOccupancy)
fi
for exp in "${exps[@]}"; do
    tmp="$here/_run_$exp.lean"
    cat "$here/Sim.lean" "$here/$exp.lean" > "$tmp"
    echo "=== $exp ==="
    lake env lean "$tmp" || { rm -f "$tmp"; exit 1; }
    rm -f "$tmp"
done
