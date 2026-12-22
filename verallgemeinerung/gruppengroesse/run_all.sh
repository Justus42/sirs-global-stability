#!/bin/sh
# Needs sympy, mpmath, numpy, scipy (exact_fractions.py needs neither).  Under two minutes on four cores.
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY exact_fractions.py > results/exact_fractions.txt &
$PY paper_cases.py > results/paper_cases.txt &
for w in waves waves_equal_d below_one three hopf; do $PY exact_sympy.py $w > results/exact_$w.txt & done
wait
for w in identity frequency derivative runs waves; do $PY check.py $w > results/check_$w.txt & done
wait
