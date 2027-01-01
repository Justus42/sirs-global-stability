#!/bin/sh
# About three minutes on 4 cores. Needs gcc, numpy, scipy.
set -e
gcc -O3 -march=native -ffast-math -o /tmp/waves waves.c -lm
gcc -O2 -o /tmp/waves_strict waves.c -lm
python3 local.py > results/local.txt
python3 range.py > results/range.txt
python3 shapes.py > results/shapes.txt
python3 explicit.py > results/explicit.txt
python3 large.py > results/large.txt
python3 large.py 1e-6 > results/large_import.txt
python3 check_wave.py > results/check_wave.txt
# positive control: bistable case of Scarabel, Coldwell, Cassidy (R0=3.75, tau=5, j=20, k_d=3.795)
for k in 17 18 19 20 21 22; do for s in 0 1 2; do echo "1 $k 18.975 3.75 $s 6000 0.02"; done; done | xargs -P4 -L1 /tmp/waves | sort -n -k2 -k5 > results/control_scarabel.txt
# halved step, doubled time, strict floating point
printf '%s\n' "1 20 50 3 0 20000 .025" "1 18 50 3 0 20000 .025" "1 22 100 3 0 40000 .025" "4 11 100 3 0 40000 .025" "4 10 100 3 0 40000 .025" "4 18 50 5 0 20000 .025" "4 9 50 3 1 20000 .025" | xargs -P4 -L1 /tmp/waves_strict | sort -n -k1 -k3 -k2 > results/check_step.txt
