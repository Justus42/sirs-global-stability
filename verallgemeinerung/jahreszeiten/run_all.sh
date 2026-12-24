#!/bin/sh
# Recomputes everything in results/ (about 13 minutes on four cores).
# Needs Python 3 with numpy, scipy, numba, joblib and matplotlib.
set -e
cd "$(dirname "$0")"
mkdir -p results
export NUMBA_NUM_THREADS=4
python3 controls.py > results/controls.txt
python3 check.py > results/check.txt
python3 scan.py 7 > results/scan_7.txt
for i in 0 1 2 3; do python3 threshold.py $i > results/thr_$i.txt; done
for i in 0 1 2 3; do python3 vaccination.py $i > results/vacc_$i.txt; done
for i in 1 2; do python3 survey.py $i > results/survey_$i.txt; done
python3 summary.py > results/summary.txt
python3 exception.py > results/exception.txt
python3 figure.py
export NUMBA_NUM_THREADS=1
python3 cities.py 1 > results/cities_1.txt
python3 summary_cities.py > results/summary_cities.txt
python3 equal_cities.py > results/equal_cities.txt
python3 recheck.py > results/recheck.txt
