#!/bin/sh
# Python 3 with numpy, scipy, python-flint. About five minutes on four cores. Searches run for a fixed time, so their counts depend on the machine.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
python3 counterexamples.py > results/counterexamples.txt
for s in 1 2; do python3 formula_check.py $s > results/formula_check_$s.txt & python3 small_movement_check.py $s > results/small_movement_check_$s.txt & done; wait
for e in E1b E2 E4; do timeout 100 python3 simulate.py $e > results/simulate_$e.txt & done; wait
for s in 1 2 3; do python3 random_networks.py $s > results/random_networks_$s.txt & done; wait
s() { python3 search.py $1 > "results/search_$(echo $1 | tr ' ' '_').txt" 2>/dev/null & }
s "5 ring loc 500 30 0 14 1"; s "3 gen loc 500 30 0 14 1"; s "2 gen all 500 30 0 14 1"; s "3 gen loc 500 30 1.05 22 1"; wait        # positive controls, must find instability
s "2 bal loc 500 30 0 20 2"; s "2 bal loc 100000 30 0 20 2"; s "3 bal loc 1000 30 0 20 2"; s "4 bal loc 1000 30 0 20 2"; wait
s "5 bal loc 500 30 0 25 2"; s "3 bal rec 500 30 0 25 2"; s "4 bal rec 500 30 0 25 2"; s "4 bal loc 10000 30 0 25 2"; wait
