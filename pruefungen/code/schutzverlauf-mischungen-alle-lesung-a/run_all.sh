#!/bin/sh
# About two minutes on four cores. identities.py is exact (sympy), the other two are floating point.
cd "$(dirname "$0")"; mkdir -p results
python3 identities.py > results/identities.txt; python3 settle.py > results/settle.txt; python3 search.py 40 > results/search.txt
