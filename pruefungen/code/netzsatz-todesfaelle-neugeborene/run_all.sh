#!/bin/sh
# about one minute on four cores; needs numpy, scipy, sympy
cd "$(dirname "$0")" || exit 1
mkdir -p results
python3 exact_newborns.py > results/exact.txt &
python3 sim_newborns.py 1 > results/sim_1.txt 2>/dev/null &
python3 sim_newborns.py 2 > results/sim_2.txt 2>/dev/null &
python3 sim_newborns.py 1 noinf > results/sim_control.txt 2>/dev/null &
python3 exact_import.py > results/exact_import.txt &
wait
