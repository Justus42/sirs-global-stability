#!/bin/sh
# Independent check of PR 184.  Usage: sh run_all.sh.  About two minutes on 4 cores; needs numpy, scipy, sympy, python-flint.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
mkdir -p results
for s in local_proof ring versionb exact_b; do $PY $s.py > results/$s.txt & done; wait
for s in realistic model_i_far exception_b second_reading; do $PY $s.py > results/$s.txt & done; wait
$PY response_search.py second > results/second_only.txt &
$PY response_search.py lethal > results/lethality.txt &
wait
