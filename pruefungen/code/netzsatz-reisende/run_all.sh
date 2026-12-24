#!/bin/sh
# needs numpy, scipy, sympy, python-flint; a few minutes on 4 cores
cd "$(dirname "$0")"; P=python3; mkdir -p results
$P exact.py > results/exact.txt & $P movement.py > results/movement.txt &
for a in "slow 0.1415" "fast 10" "none 0"; do set -- $a; $P movement_sim.py long $2 > results/movement_sim_$1.txt 2>/dev/null & done; wait
for a in "1 proof" "2 proof" "3 ctrlc" "4 noS"; do set -- $a; $P lyap.py $1 $2 > results/lyap_$2_$1.txt & done; wait
$P lyap.py 5 noTheta > results/lyap_noTheta_5.txt & for s in 1 2 3; do $P sim.py $s > results/sim_$s.txt & done; wait
for i in 0 1 2 3 4 5 6 7; do $P reducible.py $i > results/reducible_$i.txt & done; wait
for n in 1 2 3; do $P localsearch.py $n $n > results/localsearch_$n.txt & done; wait
