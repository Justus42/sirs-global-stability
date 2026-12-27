#!/bin/sh
# pip install python-flint numpy scipy sympy. lemmas_intervals.py is rigorous (a few minutes); lemma4_adversarial.py: the two symbolic lines are exact, the search is floating point.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1
mkdir -p results
python3 lemmas_intervals.py > results/lemmas_intervals.txt || exit 1
python3 lemma4_adversarial.py > results/lemma4_adversarial.txt
