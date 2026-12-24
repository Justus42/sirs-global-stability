#!/bin/sh
# Python 3.13; exact.py needs the standard library only, the others numpy, scipy, sympy. about 3 minutes
set -e
cd "$(dirname "$0")"
mkdir -p results
for p in exact threshold unique floats after; do "${PYTHON:-python3}" "$p.py" > "results/$p.txt" & done
wait
