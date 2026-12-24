#!/bin/sh
# Reviewer's own programs. Needs numpy, scipy, sympy. PY can name the interpreter.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir -p results
$PY exact.py > results/exact.txt
$PY example.py > results/example.txt
for a in "11 170 th" "12 170 th" "13 170 th" "14 170 un" "15 120 open" "17 3000 eq" "16 3000 eq" "18 60 st"; do
  $PY sim.py $a
done > results/sim.txt
