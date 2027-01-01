#!/bin/sh
# All floating point except local_proof.py (exact algebra). About 10 minutes on one core; needs numpy, scipy, mpmath, sympy.
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 local_proof.py > results/local_proof.txt
python3 chain_local.py > results/chain_local.txt
python3 local.py > results/local.txt
python3 linear_counterexample.py > results/linear_counterexample.txt
for i in 0 1 2; do python3 certificate.py $i; done > results/certificate.txt 2>/dev/null
python3 control.py > results/control.txt 2>/dev/null
python3 structure.py > results/structure.txt
for w in control partial units; do python3 star_chain.py $w; done > results/star_chain.txt
python3 four_states.py local > results/four_states.txt; python3 four_states.py star >> results/four_states.txt
for T in 20 50 100; do python3 realistic.py $T; done > results/realistic.txt
