#!/bin/sh
# about 80 seconds on 4 cores; output goes to results.txt.  Needs numpy, scipy, sympy, mpmath.
cd "$(dirname "$0")" && T=$(mktemp -d)
par() { while read -r name cmd; do sh -c "python3 $cmd" > "$T/$name" 2>&1 & done; wait; }
par <<L
01 symbolic.py
02 vdot_exact.py ok 6000
03 vdot_exact.py K 6000
04 vdot_exact.py no_new 1500
L
par <<L
05 vdot_exact.py half 1500
06 vdot_exact.py kappa 1500
07 vdot_exact.py nosat 1500
08 threshold.py max
L
par <<L
09 city_min.py K
10 city_min.py half
11 city_min.py kappa
12 city_min.py beyond
L
par <<L
13 threshold.py local
14 threshold.py run
L
cat "$T"/* > results.txt; rm -r "$T"
