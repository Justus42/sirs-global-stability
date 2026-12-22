#!/bin/sh
# Reproduces results/ in about two and a half minutes on 4 cores.  Needs numpy, scipy, sympy, mpmath.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")" && mkdir -p results
python3 sharp.py > results/sharp.txt &
python3 susceptible.py > results/susceptible.txt &
python3 local.py > results/local.txt &
wait
for a in "saturating 1" "power 2" "linear 3" "convex 4"; do python3 check_v.py $a 15 > "results/v_${a% *}.txt" & done; wait
cat results/v_*.txt > results/check_v.txt; rm results/v_*.txt
python3 simulate.py sharp 1 45 > results/s1.txt & python3 simulate.py flat 2 45 > results/s2.txt &
python3 simulate.py convex 3 45 > results/s3.txt & python3 forced_city.py 1 45 > results/f1.txt & wait
cat results/s?.txt > results/simulate.txt; rm results/s?.txt
python3 forced_city.py 2 12 control > results/f2.txt; cat results/f?.txt > results/forced_city.txt; rm results/f?.txt
for k in lyapunov city local simulate; do python3 death_rates.py $k > results/d_$k.txt & done; wait
cat results/d_*.txt > results/death_rates.txt; rm results/d_*.txt
