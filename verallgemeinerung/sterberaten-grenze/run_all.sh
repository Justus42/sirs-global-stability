#!/bin/sh
# About four minutes on four cores. Needs numpy, scipy, mpmath. Then: search.py 1|2|6 100 (table of section 5, 100 s each).
set -e; cd "$(dirname "$0")"; export OPENBLAS_NUM_THREADS=1
python3 threshold.py > results/threshold.txt
for s in 1 2 3 4; do python3 threshold_check.py $s > results/tc$s.tmp & done; wait
(cat results/tc1.tmp; tail -qn 1 results/tc[234].tmp) > results/threshold_check.txt; rm results/tc?.tmp
python3 conditions.py > results/conditions.txt
for a in A B C; do python3 wave.py $a; done > results/wave.txt
for a in "A 301 .1" "B 301 .1" "C 351 .1" "A 251 .2" "B 251 .2" "C 301 .15"; do python3 wave.py $a; done > results/g.tmp
grep residual results/g.tmp > results/wave_grids.txt; rm results/g.tmp
python3 simulate.py A 2 1e-7 > results/sim_A_long.txt & python3 simulate.py B 2 1e-7 > results/sim_B_long.txt &
python3 simulate.py A 3 1e-6 control > results/sim_A_control.txt & python3 simulate.py A 4 1e-6 noise=0.01 > results/sim_A_noise.txt & wait
python3 simulate.py C 1 1e-7 > results/sim_C.txt
python3 search.py free > results/search_free.txt
