#!/bin/sh
# about two minutes on 4 cores; needs numpy, scipy, mpmath
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY exact.py > results/exact.txt
$PY constants.py > results/constants.txt
$PY -W ignore reduced.py > results/reduced.txt
$PY -W ignore pointwise.py 15 > results/pointwise.txt
$PY -W ignore trajectories.py 35 > results/trajectories.txt
