#!/bin/sh
# Reproduces results/ in about two and a half minutes on 4 cores (time-limited, so the counts vary).  Needs numpy, scipy, mpmath.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P averages.py > results/averages.txt &
$P theorem.py 2 45 > results/theorem.txt &
$P counterexample_search.py 2 90 > results/counterexample_search_2.txt &
$P counterexample_search.py 3 90 > results/counterexample_search_3.txt &
wait
$P ansatz_hints.py 2 40 3 > results/ansatz_3.txt &
$P ansatz_hints.py 3 40 5 > results/ansatz_5.txt &
wait
