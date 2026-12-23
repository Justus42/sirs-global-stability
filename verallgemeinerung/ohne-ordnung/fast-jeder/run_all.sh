#!/bin/sh
# Rebuilds everything the report quotes, from the stored rates and waves. About 25 minutes on 4 cores.
# Needs python3 with numpy, scipy, mpmath, and g++. Run from this directory.
set -e
export OPENBLAS_NUM_THREADS=1
PY=${PY:-python3}
R=results
g++ -O3 -march=native -ffast-math -fno-finite-math-only -o /tmp/fullsim fullsim.cpp
g++ -O3 -march=native -ffast-math -fopenmp -o /tmp/monodromy monodromy.cpp
T=0.9859545617

# equilibrium, conditions (K), (Z), (B); disturbed equilibrium as start
$PY equilibrium.py $R/rates_n300.txt 300 /tmp/eq10.start .1 5 | tee $R/equilibrium_n300.txt
# stability of the wave, two methods
$PY floquet_modes.py $R/wave_n300.npz 300 -0.3 201 .012 301 .01 401 .008 | tee $R/floquet_modes_n300.txt
$PY floquet_time.py $R/start_n300.txt 0.0032865152056666667 9000 /tmp/fl300 | tee $R/floquet_time_n300.txt
# the shorter ring
$PY floquet_modes.py $R/wave_n208.npz 208 -0.2 201 .012 301 .01 | tee $R/floquet_modes_n208.txt
# control: raise muI, muR of M
$PY control.py $R/rates_n300.txt $R/wave_n300.npz 300 | tee $R/control_n300.txt
# limit family
$PY scan_limit.py 400 .015 201 .16 .01 .10 > $R/limit_scan_n400.txt &
$PY scan_limit.py 800 .01 201 .12 .006 .085 > $R/limit_scan_n800.txt &
$PY limit_large_n.py 3200 .004 401 .006 .045 > $R/limit_scan_n3200.txt &
$PY limit_large_n.py 12800 .003 401 .006 .03 > $R/limit_scan_n12800.txt &
wait
# direct simulations of the 1,800 equations (minutes each). One seed each; the 30 % run is not typical, see BERICHT.md section 3
$PY perturb.py $R/start_n300.txt /tmp/n10.start .1 1
$PY perturb.py $R/start_n300.txt /tmp/n30.start .3 2
$PY swap_rates.py $R/start_n300.txt $R/rates_n300_f100.txt /tmp/f100.start
/tmp/fullsim 16 4000000 $T < /tmp/n10.start > $R/sim_n300_noise10.txt 2> /dev/null &
/tmp/fullsim 8 9000000 $T < /tmp/n30.start > $R/sim_n300_noise30.txt 2> /dev/null &
/tmp/fullsim 6 5000000 $T < /tmp/eq10.start > $R/sim_n300_equilibrium10.txt 2> /dev/null &
/tmp/fullsim 6 4000000 $T < /tmp/f100.start > $R/sim_n300_f100.txt 2> /dev/null &
wait
