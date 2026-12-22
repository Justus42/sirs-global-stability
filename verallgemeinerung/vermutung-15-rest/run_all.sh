#!/bin/sh
# Reproduces results/ in about four minutes on 4 cores (time-limited, so the counts vary).  Needs numpy, scipy, sympy.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P symbolic.py > results/symbolic.txt &
for i in 2 3; do $P theorem.py $i 70 > results/theorem_$i.txt & done
for i in 2 3; do $P long_immunity.py $i 120 > results/long_immunity_$i.txt & done
wait
