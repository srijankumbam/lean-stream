#!/usr/bin/env bash
# V-004: T-022 overwrite-guard test. Run in WSL: bash guard_test.sh <tmp_dir> <backup_dir>
# Writes only into <tmp_dir>. Case C targets the protected T-014 table and expects a refusal;
# a backup in <backup_dir> is restored automatically if its hash ever changes.
set -u
REPO=/mnt/c/dev/lean-stream
T=$1; B=$2; PROT="$REPO/baseline/invariants/invariant_metrics.json"
case "$T" in */scratchpad/v004_guard) ;; *) echo "refusing tmp dir $T"; exit 9;; esac
rm -rf "$T"; mkdir -p "$T/empty" "$T/runs" "$T/copy"
export PATH="$HOME/tools/oss-cad-suite/bin:$PATH"
RS="python3 $REPO/baseline/run_strengthened.py --runs-dir $T/runs"
sha() { sha256sum "$PROT" | cut -c1-64; }
H0=$(sha); echo "SHA before: $H0"
restore() { [ "$(sha)" = "$H0" ] || { cp "$B/invariant_metrics.json" "$PROT"; echo "RESTORED protected table"; }; }
echo "== A: empty results dir, first run writes <results-dir>/invariant_metrics.json"
$RS --results-dir "$T/empty" >/dev/null 2>&1; echo "exit=$? exists=$(test -f $T/empty/invariant_metrics.json && echo yes)"
h1=$(sha256sum "$T/empty/invariant_metrics.json" | cut -c1-64)
echo "== B: second run, same target, no flag -> must refuse (2), file unchanged"
$RS --results-dir "$T/empty" 2>&1 | tail -2; echo "exit=${PIPESTATUS[0]} unchanged=$([ "$h1" = "$(sha256sum $T/empty/invariant_metrics.json | cut -c1-64)" ] && echo yes)"
echo "== C: --metrics-out at the protected T-014 table -> must refuse (2)"
$RS --results-dir "$T/empty" --metrics-out "$PROT" 2>&1 | tail -1; echo "exit=${PIPESTATUS[0]}"; restore
echo "== D: guard fires before any job: 3 real INDUCTION_FAILED records copied, metrics pre-created"
for f in $(grep -l '"status": "INDUCTION_FAILED"' $REPO/eval/results/baseline/*.json | head -3); do cp "$f" "$T/copy/"; done
echo '{}' > "$T/copy/invariant_metrics.json"
start=$(date +%s); $RS --results-dir "$T/copy" 2>&1 | tail -1; rc=${PIPESTATUS[0]}
echo "exit=$rc secs=$(( $(date +%s)-start )) strengthened_written=$(ls $T/copy | grep -c __strengthened) runs=$(ls $T/runs | wc -l)"
echo "== E: --overwrite-metrics explicitly replaces"
$RS --results-dir "$T/empty" --overwrite-metrics >/dev/null 2>&1; echo "exit=$?"
echo "== F: sweep.py --summary on a copy of the results dir, then with a default-path metrics file added"
mkdir -p "$T/sum"; cp $REPO/eval/results/baseline/*.json "$T/sum/"
python3 $REPO/baseline/sweep.py --summary --results-dir "$T/sum" 2>&1 | tail -4; echo "exit(without metrics)=${PIPESTATUS[0]}"
cp "$T/empty/invariant_metrics.json" "$T/sum/"
python3 $REPO/baseline/sweep.py --summary --results-dir "$T/sum" 2>&1 | tail -2; echo "exit(with metrics)=${PIPESTATUS[0]}"
restore; echo "SHA after: $(sha)"
