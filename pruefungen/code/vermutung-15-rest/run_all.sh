#!/bin/sh
# Needs sympy, numpy, z3-solver.  About one minute on four cores.
set -e
cd "$(dirname "$0")"
mkdir -p results
python3 symbolic.py > results/symbolic.txt
python3 examples.py > results/examples.txt
python3 cases.py 120 > results/cases.txt
for s in 1 2 3 4; do python3 attack.py $s 40 > results/attack_$s.txt & done
wait
