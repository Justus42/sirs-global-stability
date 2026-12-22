#!/bin/sh
# Reproduces results/ in about two minutes on 4 cores.  Needs numpy, scipy, sympy.
export OPENBLAS_NUM_THREADS=1
PY=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
for m in ok wide no_phi no_cap; do $PY check_theorem1.py $m 600 > results/theorem1_$m.txt & done
wait
$PY check_theorem1.py half 600 > results/theorem1_half.txt &
for m in ok no_square outside; do $PY check_theorem2.py $m 1500 > results/theorem2_$m.txt & done
($PY identity.py > results/identity.txt; $PY counterexample.py > results/counterexample.txt) &
wait
($PY hints.py gain > results/hints_gain.txt; $PY hints.py sim D > results/hints_sim_D.txt) &
$PY hints.py sim C > results/hints_sim_C.txt &
$PY hints.py sim B > results/hints_sim_B.txt &
wait
$PY hints.py storage > results/hints_storage.txt
$PY hints.py rates > results/hints_rates.txt
