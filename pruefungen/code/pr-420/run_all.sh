#!/bin/sh
# about six minutes; needs requirements.txt.  Only algebra.py (exact) and the first block of linear_loss.py (balls) are rigorous.
set -e
cd "$(dirname "$0")"; mkdir -p results
for f in algebra linear_loss curves realistic_check curves_scan; do python3 $f.py > results/$f.txt; done
