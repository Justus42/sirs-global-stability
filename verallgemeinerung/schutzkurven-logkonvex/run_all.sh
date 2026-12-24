#!/bin/sh
# needs numpy, scipy (used: numpy 2.5.3). About 12 minutes on 4 cores.
set -e
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 kernel_check.py > results/kernel_check.txt &
python3 delay_networks.py control 40 1 5000 > results/control.txt &
for s in 2 3; do python3 delay_networks.py falling 500 $s 25000 > results/falling_$s.txt & done
wait
for s in 2 3; do python3 delay_networks.py stretched 300 $s 25000 > results/stretched_$s.txt & done
wait
