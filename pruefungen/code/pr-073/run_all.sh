#!/bin/sh
# Needs numpy, scipy, sympy. Under a minute on four cores.
set -e
cd "$(dirname "$0")"
PY=${PY:-python3}
for f in symbolic certificate theorem14 criterion; do $PY $f.py > results/$f.txt & done
for s in 1 2 3; do $PY attack.py $s 150 > results/attack_$s.txt & done
wait
