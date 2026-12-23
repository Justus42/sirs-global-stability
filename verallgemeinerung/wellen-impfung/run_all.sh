#!/bin/sh
# Reproduces results/ in about three minutes on 4 cores.  Needs numpy, scipy, matplotlib.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
cd "$(dirname "$0")" && mkdir -p results
for s in controls survey vaccination theorem_check rule cities simulate exact_example sharpness starts cases bounds; do $PY $s.py > results/$s.txt; done
$PY figure.py > results/figure.txt
