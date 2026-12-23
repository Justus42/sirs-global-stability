#!/bin/sh
# Reproduces results/ in about two minutes on 4 cores (theorem.py is time-limited, so its counts vary).  Needs numpy, sympy.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P symbolic.py > results/symbolic.txt &
$P certify.py > results/certify.txt &
$P hand.py > results/hand.txt &
wait
for i in 1 2 3; do $P theorem.py $i 50 > results/theorem_$i.txt & done
wait
