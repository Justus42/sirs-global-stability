#!/bin/sh
# Reproduces results/ in about 50 seconds on 4 cores (time-limited, so the counts vary).  Needs numpy, sympy.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P symbolic.py > results/symbolic.txt &
$P lemma.py 2 25 > results/lemma.txt &
for i in 2 3; do $P theorem.py $i 40 > results/theorem_$i.txt & done
wait
