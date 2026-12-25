#!/bin/sh
# Needs numpy, scipy, sympy. About 90 seconds on four cores.  PYTHON=/path/to/python sh run_all.sh
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1; P=${PYTHON:-python3}
mkdir -p results
$P limits.py 80 1 0 > results/limits_1.txt &
$P limits.py 80 2 0 > results/limits_2.txt &
$P limits.py 80 3 .5 > results/limits_critical_3.txt &
($P equilibria.py 1 60 > results/equilibria.txt; $P lifelong.py > results/lifelong.txt; $P identity.py > results/identity.txt) &
wait
