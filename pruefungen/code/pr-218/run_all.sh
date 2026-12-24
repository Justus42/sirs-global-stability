#!/bin/sh
# Python 3.13 with numpy 2.5, scipy 1.18, sympy 1.14; about 1 minute
set -e
cd "$(dirname "$0")"
mkdir -p results
for p in exact steps; do "${PYTHON:-python3}" "$p.py" > "results/$p.txt" & done
wait
