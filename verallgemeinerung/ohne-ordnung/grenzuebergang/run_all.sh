#!/usr/bin/env bash
# Needs python3 with numpy, scipy and sympy. Takes about two minutes.
set -euo pipefail
cd "$(dirname "$0")"; mkdir -p results
export OMP_NUM_THREADS=1
python3 identities.py > results/identities.txt & a=$!
python3 constants.py > results/constants.txt & b=$!
python3 bounds.py wave_start.npy 1e5 > results/bounds_1e5.txt & c=$!
python3 bounds.py wave_start.npy 1e6 > results/bounds_1e6.txt & d=$!
python3 limit_values.py > results/limit_values.txt & e=$!
wait $a; wait $b; wait $c; wait $d; wait $e
tail -n 1 results/constants.txt
