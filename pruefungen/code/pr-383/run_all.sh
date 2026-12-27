#!/bin/sh
set -e
cd "$(dirname "$0")"
for f in variation waves simulate decreasing_risk; do python3 $f.py > results/$f.txt; done
