#!/bin/sh
# Runs every check of this folder (about 2 minutes on 4 cores).  Needs g++, numpy, scipy, mpmath, python-flint.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
g++ -O3 -march=native -o "$T/limits" limits.cpp
g++ -O3 -march=native -o "$T/lemma" lemma_search.cpp
python3 two_cities.py > two_cities.txt
python3 networks.py > networks.txt
python3 constant_rates.py > constant_rates.txt
for t in 0.3 1 2 3 5 10 30; do for f in 0 1; do echo $t $f 4 11 7; done; done | xargs -P4 -L1 "$T/limits" > limits.txt
python3 limits_check.py limits.txt > limits_check.txt
printf '%s\n' "2 1 0" "2 2 0" "2 3 0" "2.3 1 0" "2.3 2 0" "3 2 0" "3 3 0" "2 2 1" | xargs -P4 -I{} sh -c "$T/lemma {} 12 2" | sort > lemma_search.txt
