#!/bin/sh
# etwa vier Minuten auf 4 Kernen, 4 GB Speicher; braucht g++, OpenMP, numpy, sympy, mpmath, python-flint
set -e
cd "$(dirname "$0")" && mkdir -p results
PY=${PYTHON:-python3}; T=$(mktemp -d); X=results/xbar.npz
g++ -O3 -march=native -frounding-math -fno-fast-math -fopenmp -o kernel kernel.cpp
$PY exact.py > results/exact.txt
$PY wave_interval.py $X 12 5 "$T/small" > /dev/null
$PY test_kernel.py "$T/small" > results/test_kernel.txt
$PY wave_interval.py $X 12 5 "$T/bad" sabotage > /dev/null
$PY test_kernel.py "$T/bad" > results/test_kernel_control.txt 2>&1 && { echo "control not detected"; exit 1; }
$PY wave_interval.py $X 700 600 "$T/a" > results/wave_K700.txt
$PY wave_interval.py $X 800 700 "$T/b" > results/wave_K800.txt
$PY wave_interval.py $X 700 600 "$T/c" 1e-6 > results/wave_control.txt      # muss "NO RADIUS WORKS" melden
OPENBLAS_NUM_THREADS=1 $PY defects.py > results/defects.txt
$PY full_wave.py "$T/a/xbar.npz" 450 1e-5 1e-6 1e-7 > results/full_wave.txt
rm -r "$T"
