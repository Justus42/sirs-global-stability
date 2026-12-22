#!/bin/sh
# Needs sympy, numpy, scipy, z3-solver.  About one minute on four cores (attack.py is time-limited, so its counts vary).
set -e
cd "$(dirname "$0")"
mkdir -p results
export OPENBLAS_NUM_THREADS=1
python3 symbolic.py > results/symbolic.txt
python3 remarks.py > results/remarks.txt
python3 cases.py > results/cases.txt
for s in 1 2 3 4; do python3 attack.py $s 45 > results/attack_$s.txt & done
wait
