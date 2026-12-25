#!/bin/sh
# Rebuilds results/. About 15 minutes on 4 cores. Needs g++, numpy, scipy, matplotlib, python-flint.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1
SIM=$(mktemp -d)/simulate
g++ -O3 -march=native -ffast-math -o "$SIM" simulate.cpp
python3 checks.py "$SIM" > results/checks.txt
python3 scan.py > results/scan.txt
python3 scan.py leaky > results/scan_leaky.txt
python3 evaluate.py > results/evaluate.txt
python3 rules.py > results/rules.txt
python3 waves.py "$SIM" > results/waves.txt
python3 exact_example.py > results/exact_example.txt
python3 -W ignore fixed_interval.py > results/fixed_interval.txt
python3 -W ignore fixed_interval.py random > results/fixed_interval_random.txt
python3 falling_hazard.py > results/falling_hazard.txt
python3 scatter.py > results/scatter.txt
python3 threshold.py > results/threshold.txt
python3 threshold.py leaky > results/threshold_leaky.txt
python3 figure.py "$SIM"
