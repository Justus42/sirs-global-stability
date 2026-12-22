#!/bin/sh
# Needs sympy, numpy, scipy.  Under half a minute on four cores.
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
for f in counterexamples extra proofs trajectories; do $PY $f.py > results/$f.txt & done
wait
