#!/bin/sh
# pip install python-flint numpy scipy sympy. Only lemma5_intervals.py is rigorous (one second); the rest is floating point, about ten minutes on four cores.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore
mkdir -p results
python3 lemma5_intervals.py > results/lemma5_intervals.txt || exit 1
python3 lemma4_adversarial.py > results/lemma4_adversarial.txt
python3 ode_search.py 100 1e-2 > results/ode_search_1e-2.txt
python3 ode_search.py 60 1e-4 > results/ode_search_1e-4.txt
