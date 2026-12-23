#!/bin/sh
# about two minutes; needs numpy, scipy, sympy
cd "$(dirname "$0")" && mkdir -p results
python3 symbolic.py > results/symbolic.txt
python3 check.py zero 15 > results/zero.txt
python3 check.py zero 15 control > results/zero_control.txt
python3 check.py one 15 > results/one.txt
python3 check.py one 15 control > results/one_control.txt
python3 check.py sim 25 > results/sim.txt
python3 limit.py > results/limit.txt
