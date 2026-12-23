#!/bin/bash
# Crude rectangular starts (a stretch of the ring nearly free of infection); which of them end on the wave?
# usage: basin_step.sh workdir ; needs $1/par.txt and /tmp/sim
D=$1; H=$(cd "$(dirname "$0")"; pwd)
run(){ python3 $H/starts.py step $D/st_$1_$2.txt $1 $2; /tmp/sim $D/par.txt $D/st_$1_$2.txt 8 0 1e-4 1 $D/st_$1_$2.fin > $D/st_$1_$2.out
 echo "lo=$1 width=$2 $(grep -v '#' $D/st_$1_$2.out | tail -1)"; }
export -f run; export D H
for lo in 0.0001 0.001 0.01 0.1; do for w in 0.03 0.06 0.1 0.15 0.2 0.3 0.7 0.9; do echo $lo $w; done; done | OMP_NUM_THREADS=1 xargs -P4 -L1 bash -c 'run $0 $1' | sort
