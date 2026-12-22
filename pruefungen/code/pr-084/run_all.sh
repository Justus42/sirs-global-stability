#!/bin/sh
# Needs sympy, z3-solver, numpy.  About one minute on four cores (lemma.py and attack.py are time-limited, so counts vary).
cd "$(dirname "$0")" && mkdir -p results
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
$P symbolic.py > results/symbolic.txt && $P cases.py > results/cases.txt
$P lemma.py 1 50 > results/lemma.txt &
for i in 1 2 3; do $P attack.py $i 50 > results/attack_$i.txt & done
wait
