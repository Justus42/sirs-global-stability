#!/bin/sh
# Reproduces results/ in about 75 seconds on 4 cores (time-limited, so the counts vary).  Needs numpy, sympy.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P symbolic.py > results/symbolic.txt &
for i in 2 3; do $P theorem.py $i 70 > results/theorem_$i.txt & done
for i in 2 3; do $P above.py $i 70 > results/above_$i.txt & done
wait
