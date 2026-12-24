#!/bin/sh
# about three minutes on four cores; needs numpy, scipy, sympy, mpmath
cd "$(dirname "$0")" || exit 1
mkdir -p results
python3 exact.py > results/exact.txt &
python3 noinf.py > results/noinf.txt &
python3 scalar.py > results/scalar.txt &
( for s in 1 2 3 4; do python3 city.py $s; done; for c in half noL badB; do python3 city.py 1 $c; done ) > results/city.txt &
wait
( for s in 1 2 3; do python3 reduced.py $s; done; for c in old jump; do python3 reduced.py 1 $c; done ) > results/reduced.txt &
( python3 network.py vdot 1; python3 network.py vdot 2; python3 network.py vdot 1 noU; python3 network.py eig 1 ) > results/vdot_eig.txt &
wait
for m in "sim 1" "sim 2" "sim 3" "path 1"; do python3 network.py $m > "results/$(echo $m | tr ' ' _).txt" 2>/dev/null & done
wait
for s in 1 2; do python3 closed.py $s > results/closed_$s.txt 2>/dev/null & done
wait
