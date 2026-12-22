#!/bin/sh
# Needs numpy, scipy, sympy.
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY symbolic.py > results/symbolic.txt &
$PY numeric.py descent 11 > results/descent.txt &
$PY numeric.py descent 11 N > results/descent_control_N.txt &
$PY numeric.py ends 12 > results/ends.txt &
$PY numeric.py births 13 > results/births.txt &
wait
