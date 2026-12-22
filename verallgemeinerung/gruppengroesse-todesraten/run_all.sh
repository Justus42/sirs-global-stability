#!/bin/sh
# Runs all checks.  Needs python3 with numpy, scipy, sympy.  About one minute on 4 cores.
# PYTHON=/path/to/python sh run_all.sh
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1
mkdir -p results
rc=0
wait_all() { for p in $pids; do wait "$p" || rc=1; done; pids=; }
for w in symbolic count stability example extinction lyapunov; do
  $PY check.py $w > results/check_$w.txt 2>&1 & pids="$pids $!"
done
wait_all
for a in "30 same 1" "7 same 1" "365 same 1" "30 differ 1" "30 differ 2" "365 differ 1"; do
  $PY fatality_threshold.py $a > "results/fatality_$(echo $a | tr ' ' '_').txt" 2>&1 & pids="$pids $!"
done
wait_all
cat results/*.txt
exit $rc
