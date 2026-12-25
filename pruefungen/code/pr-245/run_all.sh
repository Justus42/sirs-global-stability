#!/bin/sh
# Rebuilds results/ (about 15 minutes on 4 cores). Needs numpy, scipy, python-flint. AUTHOR points to the author's results.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1
AUTHOR=${AUTHOR:-../../../verallgemeinerung/auffrischung/results}
python3 scan_check.py "$AUTHOR" > results/scan_check.txt
for f in theorem1 theorem2 theorem3 theorem3_far limits cross exact waves; do python3 $f.py > results/$f.txt; done
python3 waves.py special > results/waves_special.txt
