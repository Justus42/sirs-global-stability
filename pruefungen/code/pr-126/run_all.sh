#!/bin/sh
# etwa sechs Minuten auf 4 Kernen; braucht numpy, scipy, sympy
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY exact.py > results/exact.txt
$PY check.py control > results/control.txt
$PY check.py sim 12000 > results/sim.txt
$PY check.py equil 12000 > results/equil.txt
$PY check.py low 4000 > results/low.txt
