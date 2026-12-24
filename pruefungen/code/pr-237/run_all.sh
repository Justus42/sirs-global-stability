#!/bin/sh
# needs numpy, scipy, sympy, mpmath; about ten minutes on 4 cores
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1
mkdir -p results
python3 city_inequality.py 1 > results/city_inequality.txt &
python3 rule.py 1 > results/rule.txt &
wait
for a in "states 1 40" "states 2 110" "step2 1 40" "step2 2 110" "three 1 40"; do python3 waves.py $a; done > results/waves.txt &
for a in "mixed 11 1000 35" "mixed 12 1000 35" "mixed 13 1000 35" "mixed 14 1000 35" "control 1 300 6"; do timeout 115 python3 networks.py $a; done > results/networks.txt &
wait
