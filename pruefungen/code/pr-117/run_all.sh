#!/bin/sh
# Needs sympy, numpy, scipy, z3-solver.  About four minutes on four cores.  Counts of the time-limited runs vary.
# Usage: PYTHON=/path/to/python sh run_all.sh PATH_TO_THE_CHECKED_COMMIT   (for charts.py, which reads certify.py there)
SRC=$(cd "$1" && pwd)/verallgemeinerung/vermutung-15-ganz/certify.py
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
$P charts.py "$SRC" > results/charts.txt & $P delta0.py > results/delta0.txt & $P cases.py > results/cases.txt & wait
for f in z3_claims z3_hand; do
  $P $f.py list | tr ' ' '\n' | xargs -P4 -I{} $P $f.py {} 300 | sort > results/$f.txt
done
for i in 1 2; do $P exact_model.py $i 50 > results/exact_model_$i.txt & $P trajectories.py $i 50 > results/trajectories_$i.txt & done; wait
for i in 1 2; do $P attack.py $i 50 > results/attack_$i.txt & done; $P attack.py 3 50 control > results/attack_control.txt &
$P lemma3.py 1 50 > results/lemma3.txt; wait; $P lemma3.py 3 10 control > results/lemma3_control.txt
