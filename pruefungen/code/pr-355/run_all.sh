#!/bin/sh
# four cores, about three minutes
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1
python3 identities.py > results/identities.txt
python3 attack.py 60 > results/attack.txt
for i in 0 1 2; do python3 networks.py $i > results/networks_$i.txt & done
wait
