#!/bin/sh
# About one minute. Exact (sympy) only in "sym"; everything else is floating point. Needs numpy, scipy, sympy.
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
for i in 0 1 2; do python3 check_steps.py $i; done > results/steps.txt
for w in sym U sim control; do python3 check_model.py $w; done > results/model.txt
