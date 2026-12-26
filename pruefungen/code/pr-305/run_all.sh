#!/bin/sh
# Python 3 with numpy, scipy, sympy, mpmath, numba. About three minutes on four cores.
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
for s in algebra status history; do $PY $s.py > results/$s.txt; done
for p in equilibrium rk4 orbit basin radau; do $PY -W ignore example.py $p > results/example_$p.txt & done
$PY -W ignore example.py radau tenth > results/example_radau_tenth.txt &
wait
