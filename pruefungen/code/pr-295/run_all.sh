#!/bin/sh
# Recomputes results/ (about 4 minutes on 4 cores). Argument: path of the author's twin.npz. Needs numpy, scipy, sympy.
set -e
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 algebra.py > results/algebra.txt
python3 waves.py 3000 > results/waves.txt & python3 control.py "$1" > results/control.txt &
(python3 practical.py 1 1; python3 practical.py 1 0) > results/practical_exponential.txt &
(python3 practical.py 3 1; python3 practical.py 3 0) > results/practical_erlang3.txt & wait
python3 tables.py > results/tables.txt & (python3 lp.py 3; python3 lp.py 6) > results/lp.txt &
(for s in 1 2; do python3 overlap.py $s 1500; done) > results/overlap.txt & wait
for s in 1 2 3 4; do python3 twoyear.py $s > results/twoyear_$s.txt & done; wait
