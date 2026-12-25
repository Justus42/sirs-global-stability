#!/bin/sh
# Needs numpy, scipy, mpmath. About one minute on four cores.
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1
mkdir -p results
python3 identity.py > results/identity.txt &
python3 critical.py > results/critical.txt &
python3 lifelong.py > results/lifelong.txt &
for s in 1 2 3; do python3 limits.py 60 $s > results/limits_$s.txt & done
python3 spark.py > results/spark.txt &
python3 example.py > results/example.txt &
wait
cat results/*.txt
