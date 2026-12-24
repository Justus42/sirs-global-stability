#!/bin/sh
# Python 3 with numpy, scipy, sympy. About a minute on four cores.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
python3 identity.py > results/identity.txt &
python3 three_stages.py > results/three_stages.txt &
python3 check_v.py > results/check_v.txt &
python3 attack.py > results/attack.txt &
wait
