#!/bin/sh
# needs numpy, scipy, sympy, mpmath (used: numpy 2.5.5, scipy 1.18.1, sympy 1.14.0, mpmath 1.3.0). About 2 minutes on 4 cores.
set -e
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 one_city.py > results/one_city.txt
python3 converse.py > results/converse.txt
python3 remarks.py > results/remarks.txt
python3 network.py 1200 > results/network.txt
