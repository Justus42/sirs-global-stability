#!/bin/sh
# Rebuilds results/. About 10 minutes on 4 cores, most of it for boundary.py. Needs numpy, scipy, matplotlib, python-flint.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 certify_roots.py > results/certify_roots.txt
python3 adjoint_check.py > results/adjoint_check.txt
python3 periodic_wave.py > results/periodic_wave.txt
python3 simulate.py > results/simulate.txt & python3 boundary.py > results/boundary.txt & python3 shapes.py > results/shapes.txt & python3 figure.py & wait
