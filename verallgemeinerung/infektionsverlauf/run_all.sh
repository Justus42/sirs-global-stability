#!/bin/sh
# Reproduces results/ in about two minutes on 4 cores.  Needs numpy, scipy, mpmath.  PYTHON selects the interpreter.
export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
$P counterexample.py > results/counterexample.txt &
$P theorem1.py 1 > results/theorem1.txt &
$P theorem2.py 1 > results/theorem2.txt &
wait
$P hints.py ring > results/hints_ring.txt &
$P hints.py const > results/hints_const.txt &
$P hints.py late > results/hints_late.txt &
$P hints.py open 1 300 > results/hints_open.txt &
wait
