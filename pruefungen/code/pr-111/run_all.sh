#!/bin/sh
# Needs sympy, numpy, scipy.  About a minute on four cores.   PYTHON=/path/to/python sh run_all.sh
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY exact.py > results/exact.txt &
$PY -W ignore huang.py > results/huang.txt &
$PY -W ignore numeric.py bound 1 > results/bound_1.txt &
$PY -W ignore numeric.py sim 1 > results/sim_1.txt &
wait
$PY -W ignore numeric.py bound 2 > results/bound_2.txt &
$PY -W ignore numeric.py sim 2 > results/sim_2.txt &
$PY -W ignore numeric.py sim 3 > results/sim_3.txt &
wait
