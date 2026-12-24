#!/bin/sh
# Reviewer's own programs for commit ab65384 (numpy, scipy, mpmath).  About 3 minutes on 4 cores.
export OMP_NUM_THREADS=1
j() { out=$1; shift; python3 "$@" > results/$out.txt 2>&1; }
(j alg_exact alg_exact.py; j kern_exact kern_exact.py; j steps steps.py; j hist hist.py) &
(j kern_num kern_num.py; j recheck recheck.py; j sim_1 sim.py 1) &
(j net_1 net.py 1; j adv_1 adv.py 1; j sim_2 sim.py 2) &
(j net_2 net.py 2; j adv_2 adv.py 2; for v in no1 no2 nofac; do j net_control_$v net.py 5 $v 400; done) &
wait
