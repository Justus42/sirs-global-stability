#!/bin/sh
# about four minutes; needs numpy, scipy, sympy
cd "$(dirname "$0")" && mkdir -p results
python3 symbolic.py > results/symbolic.txt
python3 check.py steps 40 > results/steps.txt
python3 check.py lines 40 > results/lines.txt
python3 check.py net 30 > results/net.txt
python3 check.py net 30 control > results/net_control.txt
python3 check.py sim 60 > results/sim.txt
