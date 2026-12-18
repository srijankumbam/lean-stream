#!/usr/bin/env bash
# Run R-003 experiments. Exp1 is self-contained; Exp2 is appended to W-001/Sim.lean (shared simulator).
# Scratch only: not part of the library, not run by scripts/check_all.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../../.."
echo "=== Exp1_SeqGeneralRefuted ==="
lake env lean "$here/Exp1_SeqGeneralRefuted.lean"
tmp="$here/_run_Exp2.lean"
cat "$here/../W-001/Sim.lean" "$here/Exp2_CompositionZoo.lean" > "$tmp"
echo "=== Exp2_CompositionZoo ==="
lake env lean "$tmp" || { rm -f "$tmp"; exit 1; }
rm -f "$tmp"
