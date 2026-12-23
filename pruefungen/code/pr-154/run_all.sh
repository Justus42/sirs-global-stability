#!/bin/bash
# Rebuilds the numbers of pruefungen/pr-154.md. Needs python3 with numpy, scipy, mpmath, and g++ (x86-64, libquadmath).
# usage: run_all.sh ; needs pr-135-numerik (merged with Pull Request 138) and, for one comparison, Pull Request 154. Work files go to /tmp/w. The parts were run one by one, never the whole script in one piece. About 1.5 hours.
set -e
cd "$(dirname "$0")"; W=/tmp/w; mkdir -p $W results; export PYTHONDONTWRITEBYTECODE=1
F="-O3 -march=native -ffast-math -fno-finite-math-only"
g++ $F -o /tmp/sim sim.cpp; g++ $F -o /tmp/simlog simlog.cpp; g++ $F -DREAL=0 -pthread -o /tmp/ringmap0 ringmap.cpp
g++ -O3 -march=native -DREAL=1 -pthread -o /tmp/ringmap1 ringmap.cpp; g++ -O3 -march=native -DREAL=2 -pthread -o /tmp/ringmap2 ringmap.cpp -lquadmath
python3 -c "import model; model.write_params('$W/par.txt')"; for s in 3 4 5; do python3 radau_coeffs.py $s $W/radau$s.txt; done
python3 check_rates.py > results/check_rates.txt
bash basin_step.sh $W > results/basin_step.txt
# wave, method 1: from the 400-pair wave of an earlier review (origin: pruefungen/code/pr-135-numerik/results/wave_quad.txt)
python3 homotopy.py ../pr-135-numerik/results/wave_quad.txt 512 $W/hom.npz 4096
python3 -c "import numpy as np; from to_ring import *; X=np.load('$W/hom.npz')['X']; np.save('$W/w4096.npy',X); np.savetxt('$W/f4096.txt',ring(X,pars()),fmt='%.17g')"
# wave, method 2
python3 shoot.py $W/f4096.txt 0.003286515205 /tmp/ringmap1 /tmp/ringmap0 $W/radau5.txt 160 3 $W/s160
python3 shoot.py $W/s160.x $(cat $W/s160.tau) /tmp/ringmap2 /tmp/ringmap0 $W/radau5.txt 160 3 $W/q160
# multipliers
for c in "radau5 160 1" "radau5 80 0" "radau5 40 0" "radau4 80 0" "radau3 160 0"; do set -- $c
  /tmp/ringmap$3 $W/par.txt $W/$1.txt $W/q160.x $(cat $W/q160.tau) $2 $W/J_$1_$2 1 4; done
python3 floquet.py a:$W/J_radau5_160.jac b:$W/J_radau5_80.jac c:$W/J_radau5_40.jac d:$W/J_radau4_80.jac e:$W/J_radau3_160.jac > results/floquet.txt
python3 resolvent.py $W/J_radau5_160.jac 0.74 4 > results/resolvent.txt
for a in "-0.35 20" "0.1 8" "1.0 5"; do set -- $a; python3 winding.py $W/w4096.npy 2048 $1 $2 700; done > results/winding.txt
python3 compare_start.py ../../../verallgemeinerung/ohne-ordnung/fast-jeder/results/start_n300.txt $W/w4096.npy > results/compare_start.txt
python3 transient.py $W/J_radau5_80.jac > results/transient.txt; python3 extras.py $W/w4096.npy > results/extras.txt
# simulations
bash basin_noise.sh $W 4 > results/basin_noise.txt
python3 zcontrol.py $W/q160.x /tmp/sim "slow_S:2.1e-7:1:40000" > results/zcontrol_slow_S.txt
python3 zcontrol.py $W/q160.x /tmp/simlog "strong_death:1:5.2e6:20000" > results/zcontrol_strong_death_log.txt
python3 ramp.py $W/q160.x /tmp/sim 20 40 50 56 60 62 63 65 70 > results/ramp.txt
for k in all one; do python3 outbreak.py $W/o.txt 1e-6 $k; /tmp/simlog $W/par.txt $W/o.txt 12 0 1e-4 1 $W/o.fin; done
