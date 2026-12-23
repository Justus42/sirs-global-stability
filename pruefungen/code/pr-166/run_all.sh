#!/bin/sh
# about two minutes on four cores
cd "$(dirname "$0")" || exit 1
mkdir -p results
python3 exact.py > results/exact.txt &
for k in 1 2; do python3 network.py lyapunov $k > results/lyapunov_$k.txt & done
python3 network.py simulate 3 > results/simulate_3.txt &
wait
for k in 1 2; do python3 adversary.py $k > results/adversary_$k.txt & done
wait
