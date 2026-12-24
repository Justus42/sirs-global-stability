#!/bin/sh
# needs numpy, scipy, sympy; about three minutes
# reread_table.py is separate, see its first lines
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for f in examples_exact shorter_immunity uniqueness simulate condition_b text_claims rare_moves remark_theorem3; do python3 $f.py > results/$f.txt & done
for f in formula_exact theorem2; do (python3 $f.py 1; python3 $f.py 2 short) > results/$f.txt & done
wait
for a in "1 3" "2 4" "4 5"; do set -- $a; python3 search_balanced.py $1 $2 > results/search_balanced_$2.txt & done
wait
