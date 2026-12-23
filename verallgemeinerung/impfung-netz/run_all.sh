#!/bin/sh
# Reproduces results/ in about half a minute on 4 cores.  Needs numpy, scipy, sympy.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P symbolic.py > results/symbolic.txt &
$P lemmas.py > results/lemmas.txt &
$P coverage.py > results/coverage.txt &
$P network.py a 1 25 > results/network_a.txt &
$P network.py b 2 25 > results/network_b.txt &
$P network.py ab 3 25 > results/network_ab.txt &
wait
