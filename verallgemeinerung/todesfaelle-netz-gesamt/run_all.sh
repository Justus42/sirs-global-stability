#!/bin/sh
# about half a minute
cd "$(dirname "$0")" || exit 1
mkdir -p results
python3 identities.py > results/identities.txt
for s in 1 2 3; do python3 network.py $s > results/network_$s.txt & done
wait
