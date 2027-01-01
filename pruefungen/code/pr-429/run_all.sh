#!/bin/sh
# Under two minutes. identities.py is exact (sympy), the other two are floating point.
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
for p in identities chains averages; do python3 $p.py > results/$p.txt; done
