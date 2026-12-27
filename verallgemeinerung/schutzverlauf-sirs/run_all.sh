#!/bin/sh
# about 30 seconds; needs numpy
cd "$(dirname "$0")" || exit 1
python3 check.py > results/check.txt
