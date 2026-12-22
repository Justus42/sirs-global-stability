#!/bin/sh
# Reproduces results/ in about two minutes on 4 cores.  Needs numpy, scipy, sympy.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")" && mkdir -p results
(python3 symbolic.py; python3 symbolic_equal.py) > results/symbolic.txt &
for i in 1 2; do python3 -W ignore inequality4.py $i 60000 > results/inequality4_$i.txt & done; wait
for i in 1 2 3; do python3 -W ignore flow.py $i 450 > results/flow_$i.txt & done
python3 -W ignore flow.py 1 450 control > results/flow_control.txt & wait
