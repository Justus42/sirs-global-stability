#!/bin/bash
# Wave times exp(sigma N(0,1)) in all 1800 values, 9 turns each; does it return?  usage: basin_noise.sh workdir jobs
D=$1; H=$(cd "$(dirname "$0")"; pwd); export D H
run(){ python3 $H/perturb.py $D/q160.x $D/bn_$1_$2.txt $1 $2; /tmp/sim $D/par.txt $D/bn_$1_$2.txt 8.873591 10142.4552262 0 8.873591 $D/bn_$1_$2.fin > $D/bn_$1_$2.out
 grep -v '#' $D/bn_$1_$2.out | tail -1 | awk -v s=$1 -v q=$2 '{print "sigma",s,"seed",q,"  vC",$4,$5,"  max|q-1|",$6, ($5>1.5?" WAVE":" equilibrium or else")}'; }
export -f run
for s in 0.1 0.2 0.3 0.4; do for q in 11 12 13 14 15 16 17 18; do echo $s $q; done; done | xargs -P$2 -L1 bash -c 'run $0 $1'
