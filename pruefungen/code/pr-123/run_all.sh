#!/bin/sh
# Needs numpy, scipy, sympy, mpmath.  About four minutes on four cores.  functional.py and networks.py are time limited, so their counts vary.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
P=${PYTHON:-python3}
$P exact.py > results/exact.txt & $P text_claims.py > results/text_claims.txt & $P lemmas.py > results/lemmas.txt & $P certificate.py 1 600 > results/certificate.txt & wait
for i in 1 2 3; do $P functional.py $i 45 > results/functional_$i.txt & done; $P functional.py 4 45 control > results/functional_control.txt & wait
for i in 1 2 3; do $P networks.py $i 45 > results/networks_$i.txt & done; wait
for i in 1 2 3 4; do $P convergence.py $i 240 > results/convergence_$i.txt & done; wait
