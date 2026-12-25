#!/bin/sh
# Recomputes everything in results/ and the figure (about 8 minutes on one core).
# Needs Python 3 with numpy, scipy and matplotlib.
set -e
cd "$(dirname "$0")"
mkdir -p results
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 exact.py > results/exact.txt
python3 independence.py > results/independence.txt
python3 twin.py > results/twin.txt
python3 criterion.py > results/criterion.txt
for y in 3 6; do python3 kernel.py $y; done > results/kernel.txt
python3 kernel.py 3 c > results/kernel_c.txt
for m in outbreak endemic shape observation; do python3 practical.py $m > results/practical_$m.txt; done
python3 figure.py
