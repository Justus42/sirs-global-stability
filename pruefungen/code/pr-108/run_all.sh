#!/bin/sh
# Needs sympy, numpy, scipy and ../pr-099/counterexamples.py.  A few minutes on four cores for the first part, about ten more for the last two lines.
# PYTHON=/path/to/python sh run_all.sh
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
for w in symbolic known uniqueness stability extinction lyapunov tables; do $PY -W ignore theorems.py $w > results/$w.txt & done
$PY -W ignore wave_example.py > results/wave_example.txt &
wait
$PY thresholds.py several 7,30,365 4 gamma > results/several_gamma.txt
$PY thresholds.py several 30 4 r > results/several_r.txt
$PY thresholds.py waves 7,30,365 4 gamma > results/waves.txt
R0MIN=1.05 $PY thresholds.py waves 30 4 gamma > results/waves_R0_from_1.05.txt
# added for the second reading
$PY waves_same.py 4 > results/waves_same.txt
$PY several_above_one.py 4 > results/several_above_one.txt
