#!/bin/sh
# needs numpy, scipy, sympy (used: numpy 2.5.3, scipy 1.18.1). About 3 minutes on 4 cores. Usage: run_all.sh [output directory]
set -e
cd "$(dirname "$0")"; O=${1:-results}; mkdir -p "$O"; export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 identities.py > "$O/identities.txt"
python3 eq3.py > "$O/eq3.txt" & python3 stability.py > "$O/stability.txt" & python3 network.py control 1 40 > "$O/network_control_1.txt" & wait
for s in 1 2 3; do echo "logconvex $s 40"; done | xargs -P3 -L1 sh -c 'python3 network.py $0 $1 $2 > "'"$O"'/network_$0_$1.txt"'
for s in 1 2; do for w in main last; do for k in steps heavy sum control; do echo "$k $w $s"; done; done; done |
  xargs -P4 -L1 sh -c 'python3 ineq51.py $0 $1 $2 100 > "'"$O"'/ineq51_$0_$1_$2.txt"'
