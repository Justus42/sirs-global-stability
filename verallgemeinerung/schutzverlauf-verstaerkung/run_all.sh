#!/bin/sh
# needs numpy, scipy, mpmath, python-flint; about one minute
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1
python3 cvlp.py > results/cvlp.txt &
python3 checks.py > results/checks.txt &
python3 wave.py > results/wave.txt &
python3 hazard_counterexample.py > results/hazard_counterexample.txt &
python3 r0_range.py > results/r0_range.txt &
python3 threshold_table.py > results/threshold_table.txt &
python3 threshold_check.py > results/threshold_check.txt &
wait
python3 lp1.py > results/lp1.txt
python3 star6.py 100 24 100 > results/star6.txt
