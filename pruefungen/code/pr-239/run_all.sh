#!/bin/sh
# Reviewer's programs for pull request 239. Needs numpy and scipy, about five minutes on four cores.
# usage: run_all.sh DIR   DIR = results folder of the author (state_*.npz: start of the search for the waves; search_start_*.npz: rates)
cd "$(dirname "$0")" || exit 1
A=${1:?usage: run_all.sh DIR}; P=${PYTHON:-python3}; export OPENBLAS_NUM_THREADS=1; mkdir -p results
$P kc.py > results/kc.txt & $P z_and_k.py > results/z_and_k.txt & $P h_forced.py > results/h_forced.txt &
(for n in A B C; do for K in 300 600 1200; do $P waves.py $n $A/state_$n.npz $K | grep -v ' it '; done; done) > results/waves.txt & wait
for n in A B C; do $P ring.py $n $A/state_$n.npz 900 spectrum 12 > results/ring_$n.txt & done; wait
for e in 0.02 -0.02; do $P ring.py A $A/state_A.npz 900 sides $e > results/sides_$e.txt & done
for c in "1 900" "2 900"; do set -- $c; $P slow.py $A/search_start_$1.npz $1 $2 > results/slow_$1.txt & done; wait
for c in "6 700" "12 500"; do set -- $c; $P slow.py $A/search_start_$1.npz $1 $2 > results/slow_$1.txt & done; wait
$P one_city.py free 1 80 > results/one_city_1.txt & $P one_city.py free 2 80 > results/one_city_2.txt &
$P one_city.py nu0 3 80 > results/one_city_3.txt & $P one_city.py death 4 80 > results/one_city_4.txt & wait
