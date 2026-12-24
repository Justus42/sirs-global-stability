#!/bin/sh
# reviewer's programs, about 7 minutes on 4 cores; needs numpy, scipy, sympy, mpmath
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir -p results
PY=${PY:-python3}
$PY exact.py > results/exact.txt
$PY one.py > results/one.txt
$PY kernel_mp.py > results/kernel_mp.txt
for i in 1 2; do $PY kernel.py $i; done > results/kernel.txt
(for r in I II vacc edgeI edgeII coal12 coal23 deadly mu0 few many; do echo "1 150 $r"; done; for t in "I P" "I H" "I vp" "II M" "II q" "vacc imp"; do echo "2 150 $t"; done) | xargs -P4 -L1 $PY city.py > results/city_probe.txt
for s in 11 12; do for r in few mu0 coal12 I II vacc edgeI edgeII coal23 deadly many; do echo "$s 450 $r"; done; done | xargs -P4 -L1 $PY recheck.py > results/city_big.txt
(for i in 21 22 23 24; do echo "$i 60 end"; echo "$i 30 orbit"; done; echo "21 30 orbit noU") | xargs -P4 -L1 $PY net.py > results/net.txt
(echo "1 12 ctl"; for i in 31 32 33 34 35; do echo "$i 36 D"; done; echo "41 36 open"; echo "42 36 open") | xargs -P4 -L1 $PY periodic.py > results/periodic.txt
(for i in "31 36 D" "32 36 D" "34 36 D" "42 36 open"; do echo $i; done) | xargs -P4 -L1 $PY periodic_mp.py > results/periodic_mp.txt
