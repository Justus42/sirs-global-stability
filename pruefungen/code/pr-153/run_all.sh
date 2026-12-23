#!/bin/sh
# Needs numpy, scipy, sympy, mpmath.  About four minutes on four cores.  attack.py, networks.py and convergence.py are time limited, so their counts vary.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
$P exact.py > results/exact.txt & $P claims.py > results/claims.txt & wait
for i in 1 2 3 4; do $P attack.py $i 60 > results/attack_$i.txt & done; wait
for i in 1 2 3 4; do $P networks.py $i 55 > results/networks_$i.txt & done; wait
for i in 1 2 3 4; do $P convergence.py $i 55 > results/convergence_$i.txt & done; wait
