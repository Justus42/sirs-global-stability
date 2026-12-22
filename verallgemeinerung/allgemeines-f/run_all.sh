#!/bin/sh
# Reproduces results/ in about two minutes on 4 cores.  Needs numpy, scipy, sympy.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")" && mkdir -p results
python3 identity.py > results/identity.txt
for k in closed equal D wrongK; do python3 check_v.py $k 1 40 > results/v1_$k.txt & done; wait
for k in "D 2" "equal 2" "notD 1"; do python3 check_v.py $k 40 > "results/v2_${k% *}.txt" & done; wait
cat results/v?_*.txt > results/check_v.txt; rm results/v?_*.txt
for k in "notD 1" "not6 1" "not6 2" "control 1"; do python3 simulate.py $k 40 > "results/s_$k.txt" 2>/dev/null & done; wait
cat results/s_*.txt > results/simulate.txt; rm results/s_*.txt
