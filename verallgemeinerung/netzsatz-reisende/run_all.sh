#!/bin/sh
# needs numpy, scipy, sympy, python-flint; about one minute on 4 cores (movement_search.py is not included)
cd "$(dirname "$0")"
python3 identities.py > results/identities.txt &
python3 identities_deaths.py > results/identities_deaths.txt &
python3 lyapunov_import.py > results/lyapunov_import.txt &
python3 movement_exact.py > results/movement_exact.txt &
python3 movement_simulate.py > results/movement_simulate.txt &
wait
for s in 1 2 3; do python3 simulate_import.py $s > results/simulate_import_$s.txt & done; wait
for s in 1 2 3; do python3 simulate_import.py $s one > results/simulate_import_one_$s.txt & done; wait
for s in 1 2 3; do python3 simulate_deaths.py $s > results/simulate_deaths_$s.txt & done; wait
