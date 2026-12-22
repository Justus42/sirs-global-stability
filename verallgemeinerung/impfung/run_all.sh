#!/bin/sh
# Reproduces results/ in about a minute on 4 cores.  Needs numpy, scipy, sympy.
export OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")" && mkdir -p results
python3 exact.py > results/exact.txt &
(python3 check_v.py 1; python3 check_v.py 2; python3 check_v.py 2 control) > results/check_v.txt &
(for m in proven open; do python3 sairs.py $m 1; python3 sairs.py $m 1 control; done; python3 sairs.py first 1) > results/sairs.txt &
wait
(python3 search.py control 1 1; for n in 1 2 3; do python3 search.py local $n 1; done) > results/local.txt &
(python3 search.py simulate 200 1; python3 search.py simulate 200 2) > results/simulate.txt &
(python3 open_inequality.py inside 1; python3 open_inequality.py inside 2; python3 open_inequality.py outside 1) > results/open_inequality.txt &
wait
