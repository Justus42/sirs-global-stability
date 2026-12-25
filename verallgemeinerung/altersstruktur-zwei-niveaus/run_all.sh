#!/usr/bin/env bash
# Recreates everything in results/ (about one minute). Needs python-flint, numpy, matplotlib.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
python3 check_exact.py > results/check_exact.txt
python3 equilibria.py > results/equilibria.txt
python3 measure.py 20 120 320 > results/measure_120.txt &
python3 measure.py 20 50 260 > results/measure_50.txt &
python3 measure.py 80 100 640 > results/measure_100.txt &
for p in $(jobs -p); do wait "$p"; done
python3 simulate.py > results/simulate.txt
