#!/bin/sh
# Reproduces results/ in about one minute.  Needs numpy, scipy, matplotlib.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
cd "$(dirname "$0")" && mkdir -p results
for s in one_city network checks; do $PY $s.py > results/$s.txt; done
$PY figure.py
