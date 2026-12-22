#!/usr/bin/env bash
# V-004 rerun after the T22-1 fix: default metrics now go to <results-dir>_metrics/.
# Usage (WSL): bash guard_test_v2.sh <tmp_dir ending in scratchpad/v004_guard2> <backup_dir>
set -u
REPO=/mnt/c/dev/lean-stream
T=$1; B=$2; PROT="$REPO/baseline/invariants/invariant_metrics.json"
case "$T" in */scratchpad/v004_guard2) ;; *) echo "refusing tmp dir $T"; exit 9;; esac
rm -rf "$T"; mkdir -p "$T/empty" "$T/runs" "$T/copy"
export PATH="$HOME/tools/oss-cad-suite/bin:$PATH"
RS="python3 $REPO/baseline/run_strengthened.py --runs-dir $T/runs"
sha() { sha256sum "$PROT" | cut -c1-64; }
H0=$(sha); echo "SHA before: $H0"
restore() { [ "$(sha)" = "$H0" ] || { cp "$B/invariant_metrics.json" "$PROT"; echo "RESTORED protected table"; }; }
echo "== A: first run writes <results-dir>_metrics/invariant_metrics.json, nothing in results dir"
$RS --results-dir "$T/empty" >/dev/null 2>&1; echo "exit=$? default=$(test -f $T/empty_metrics/invariant_metrics.json && echo yes) in_results_dir=$(ls $T/empty | wc -l)"
h1=$(sha256sum "$T/empty_metrics/invariant_metrics.json" | cut -c1-64)
echo "== B: second run, no flag -> refuse (2), unchanged"
$RS --results-dir "$T/empty" 2>&1 | tail -1; echo "exit=${PIPESTATUS[0]} unchanged=$([ "$h1" = "$(sha256sum $T/empty_metrics/invariant_metrics.json | cut -c1-64)" ] && echo yes)"
echo "== C: --metrics-out at the protected T-014 table -> refuse (2)"
$RS --results-dir "$T/empty" --metrics-out "$PROT" 2>&1 | tail -1; echo "exit=${PIPESTATUS[0]}"; restore
echo "== D: guard before any job (3 real INDUCTION_FAILED records, default metrics pre-created)"
for f in $(grep -l '"status": "INDUCTION_FAILED"' $REPO/eval/results/baseline/*.json | head -3); do cp "$f" "$T/copy/"; done
mkdir -p "$T/copy_metrics"; echo '{}' > "$T/copy_metrics/invariant_metrics.json"
start=$(date +%s); $RS --results-dir "$T/copy" 2>&1 | tail -1; rc=${PIPESTATUS[0]}
echo "exit=$rc secs=$(( $(date +%s)-start )) strengthened_written=$(ls $T/copy | grep -c __strengthened)"
echo "== E: --overwrite-metrics replaces (previously crashed)"
$RS --results-dir "$T/empty" --overwrite-metrics >/dev/null 2>&1; echo "exit=$?"
echo "== F: sweep.py --summary on a copy of the results dir after a default-path run there"
mkdir -p "$T/sum"; cp $REPO/eval/results/baseline/*.json "$T/sum/"
$RS --results-dir "$T/sum" >/dev/null 2>&1; echo "runner exit=$? (all 51 strengthened records exist, so jobs are skipped)"
echo "metrics in results dir: $(test -f $T/sum/invariant_metrics.json && echo yes || echo no); sibling: $(test -f $T/sum_metrics/invariant_metrics.json && echo yes || echo no)"
python3 $REPO/baseline/sweep.py --summary --results-dir "$T/sum" 2>&1 | tail -4; echo "summary exit=${PIPESTATUS[0]}"
restore; echo "SHA after: $(sha)"
