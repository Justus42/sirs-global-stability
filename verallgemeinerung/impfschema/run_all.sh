#!/bin/sh
# Rebuilds results/. About 9 minutes on 4 cores. Needs g++, numpy, scipy, matplotlib, python-flint.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
SIM=$(mktemp -d)/simulate
g++ -O3 -march=native -ffast-math -fopenmp -o "$SIM" simulate.cpp
python3 short_infection.py > results/short_infection.txt
python3 spread_rule.py > results/spread_rule.txt
python3 compare.py > results/compare.txt
python3 compare.py leaky > results/compare_leaky.txt
python3 stages_exact.py > results/stages_exact.txt
python3 clock_gradual.py > results/clock_gradual.txt
python3 calendar_kernel.py attack 44 > results/calendar_attack.txt
python3 calendar_all_or_nothing.py > results/calendar_all_or_nothing.txt
python3 gradual_compare.py > results/gradual_compare.txt
python3 gradual_waves.py "$SIM" > results/gradual_waves.txt
python3 gradual_waves.py "$SIM" figure
python3 age_schedule.py > results/age_schedule.txt
g++ -O2 -o "$SIM"_ce counterexample.cpp
python3 counterexample.py "$SIM"_ce > results/counterexample.txt
