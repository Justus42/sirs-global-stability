#!/bin/sh
# Needs numpy, scipy, sympy, mpmath.  About one minute on four cores.
cd "$(dirname "$0")" && mkdir -p results && export OMP_NUM_THREADS=1
PY=${PYTHON:-python3}
$PY identity.py > results/identity.txt &
$PY identity.py symbolic > results/identity_symbolic.txt &
$PY check_theorem.py sim 2> /dev/null > results/sim.txt &
wait
for v in ok no_rho0 no_S no_N no_rho; do $PY check_theorem.py $v; done > results/check_theorem.txt
for s in 1 2 3; do $PY attack.py $s > results/attack_$s.txt & done
$PY attack.py 1 drop > results/attack_drop.txt &
wait
