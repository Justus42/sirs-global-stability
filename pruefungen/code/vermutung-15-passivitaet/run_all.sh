#!/bin/sh
# Needs Python with numpy, scipy, z3-solver.  About a minute on four cores (attack.py and trajectories.py are
# time-limited, so their counts vary).
cd "$(dirname "$0")" && mkdir -p results
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
$P cases.py > results/cases.txt &
$P identities.py > results/identities.txt &
$P open_list.py > results/open_list.txt &
wait
for s in 1 2 3 4; do $P attack.py $s 28 > results/attack_$s.txt & done
wait
for s in 1 2 3 4; do $P trajectories.py $s 22 > results/trajectories_$s.txt & done
wait
