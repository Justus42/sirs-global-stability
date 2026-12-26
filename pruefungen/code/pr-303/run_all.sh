#!/bin/sh
# Needs python3 with numpy and sympy. About a minute on four cores.
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1
PY=${PYTHON:-python3}
printf '%s\n' "small_n.py A" "small_n.py 3 0" "small_n.py 3 1" "small_n.py 4" "small_n.py 3 2" "small_n.py 2 0" \
  "small_n.py 2 1" "small_n.py 2 2" "examples_strict.py" "count_all.py" |
  xargs -P 4 -I{} sh -c "$PY {} > \"results/part_\$(echo {} | tr ' ' _).txt\"" || exit 1
cd results || exit 1
cat part_small_n.py_A.txt part_small_n.py_2_*.txt part_small_n.py_3_*.txt part_small_n.py_4.txt > small_n.txt
mv part_examples_strict.py.txt examples_strict.txt
mv part_count_all.py.txt count_all.txt
rm part_small_n.py_*.txt
