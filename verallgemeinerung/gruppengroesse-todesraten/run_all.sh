#!/bin/sh
# Runs all checks.  Needs python3 with numpy, scipy, sympy.  About ten minutes on 4 cores, most of it for fatality_threshold.py.
# PYTHON=/path/to/python sh run_all.sh
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1
mkdir -p results
rc=0
wait_all() { for p in $pids; do wait "$p" || rc=1; done; pids=; }
for w in symbolic count stability example waves extinction lyapunov; do
  $PY check.py $w > results/check_$w.txt 2>&1 & pids="$pids $!"
done
wait_all
# each of these uses 4 processes itself
for a in "7 same" "30 same" "365 same" "7 differ" "30 differ" "365 differ"; do
  $PY fatality_threshold.py $a > "results/fatality_$(echo $a | tr ' ' '_').txt" 2>&1 || rc=1
done
cat results/*.txt
exit $rc
