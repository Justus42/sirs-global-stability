#!/bin/sh
# about 7 minutes on 4 cores; needs numpy, scipy, sympy
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p results
python3 phase.py > results/phase.txt
python3 local.py 20000 > results/local.txt
python3 storage.py 1000 > results/storage.txt
python3 joint.py 200 > results/joint.txt
python3 shares.py 20000 > results/shares.txt
python3 -W ignore network.py 2000 > results/network.txt
python3 examples.py > results/examples.txt
python3 realistic.py > results/realistic.txt
python3 lethality.py > results/lethality.txt
python3 after_review.py > results/after_review.txt
