#!/bin/sh
# about one minute on four cores
cd "$(dirname "$0")" || exit 1
python3 identities.py > results/identities.txt &
python3 kernel.py 1 > results/kernel_1.txt &
python3 kernel.py 2 > results/kernel_2.txt &
wait
python3 network.py 1 > results/network_1.txt &
python3 network.py 2 > results/network_2.txt &
wait
