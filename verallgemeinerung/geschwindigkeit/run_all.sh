#!/bin/sh
# Reproduces results/ in about a minute on 4 cores. Needs numpy and scipy.
export OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")" && mkdir -p results
python3 spectrum.py > results/spectrum.txt &
python3 limits.py > results/limits.txt &
python3 examples.py > results/examples.txt &
(python3 settle.py seeds; for r in 1.5 3 6; do python3 settle.py $r; done) > results/settle.txt &
wait
