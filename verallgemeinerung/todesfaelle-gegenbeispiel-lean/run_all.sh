#!/bin/sh
# Python 3 with sympy, numpy, scipy; about ten seconds.
cd "$(dirname "$0")" || exit 1
python3 identities.py > results/identities.txt
python3 constants.py > results/constants.txt
python3 simulate.py 1e4 1e5 1e6 > results/simulate.txt
