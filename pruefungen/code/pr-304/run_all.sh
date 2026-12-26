#!/bin/sh
# numpy, scipy, numba, sympy, mpmath; about six minutes on four cores
set -e
cd "$(dirname "$0")"; mkdir -p results
python3 -W ignore ident.py > results/ident.txt
python3 -W ignore thm.py > results/thm.txt
python3 -W ignore meetctl.py > results/meetctl.txt
python3 reduc.py > results/reduc.txt
python3 satz2.py > results/satz2.txt
python3 ring.py > results/ring.txt
for m in fold pd lim; do python3 tab.py $m > results/$m.txt; done
python3 saddle.py > results/saddle.txt
python3 other2.py > results/other2.txt
python3 other.py "[(.02,2.85,250),(.05,2.85,250),(.1,2.85,250),(.3,2.85,250)]" 1 > results/other.txt
