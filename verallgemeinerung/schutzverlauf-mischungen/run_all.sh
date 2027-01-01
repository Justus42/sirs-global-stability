#!/bin/sh
# needs numpy, scipy; a few minutes. Only lemma_check.py (exact, standard library) is part of the proof.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore
mkdir -p results
python3 lemma_check.py > results/lemma_check.txt || exit 1
python3 check.py > results/check.txt || exit 1
python3 reach.py > results/reach.txt
python3 slow_limit.py > results/slow_limit.txt
python3 mixsearch.py 2500 100 > results/mixsearch.txt
python3 focus.py 1500 > results/focus.txt
python3 extend_check.py > results/extend_check.txt
python3 extended_check.py > results/extended_check.txt || exit 1
python3 extended_num.py > results/extended_num.txt
