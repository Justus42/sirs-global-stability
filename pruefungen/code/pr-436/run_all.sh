#!/bin/sh
# About ten seconds. identities.py is exact (sympy), band.py is floating point.
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
for p in identities band; do python3 $p.py > results/$p.txt; done
