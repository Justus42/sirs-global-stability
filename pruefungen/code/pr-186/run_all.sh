#!/bin/sh
# Recomputes results/ (about ten minutes on four cores).  usage: run_all.sh FOLDER, the folder
# verallgemeinerung/jahreszeiten of PR 186.  Needs g++ with OpenMP; cross.py also numpy and numba.
set -e
PR=$(cd "$1" && pwd)
cd "$(dirname "$0")"
B=$(mktemp -d)
for f in main_case window thresholds survey start_dependence vaccination vaccination_fine networks rsv; do
  g++ -O3 -march=native -ffast-math -fno-finite-math-only -fopenmp $f.cpp -o "$B/$f"
done
for f in main_case window thresholds start_dependence vaccination vaccination_fine rsv; do "$B/$f" > results/$f.txt; done
"$B/survey" "$PR/results/survey_1.txt" "$PR/results/survey_2.txt" > results/survey.txt
for m in equal sairs sync random search example; do "$B/networks" $m > results/networks_$m.txt; done
python3 cross.py "$PR" > results/cross.txt
