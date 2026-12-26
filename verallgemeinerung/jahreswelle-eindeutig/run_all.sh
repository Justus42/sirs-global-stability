#!/bin/sh
# numpy, scipy, numba, matplotlib; about six minutes on four cores
set -e
cd "$(dirname "$0")"; mkdir -p results
python3 shapes.py 40 4,6,8,8.3,10 4,8,15 > results/shapes.txt
python3 cosine.py 1.0,0.5,0.3,0.2,0.1,0.05,0.02,0.01 > results/cosine.txt
python3 walk.py 11 > results/walk.txt
python3 limit.py > results/limit.txt
python3 second.py > results/second.txt
python3 melnikov.py > results/melnikov.txt
python3 network.py > results/network.txt
python3 theorem.py > results/theorem.txt
python3 netcosine.py 14 > results/netcosine.txt
python3 figure.py
