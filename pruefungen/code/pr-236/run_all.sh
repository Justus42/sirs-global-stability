#!/bin/sh
# Python 3 with numpy, scipy, sympy, mpmath. About four minutes on four cores.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
python3 exact.py > results/exact.txt &
for p in vdot climb wide; do python3 search.py $p > results/$p.txt & done
wait
for p in eig sim0 sim1 sim2; do python3 search.py $p > results/$p.txt & done
wait
