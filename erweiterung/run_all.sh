#!/bin/sh
# Reproduces results/ in a few minutes on 4 cores.  Needs numpy, scipy, sympy, jax.
export OPENBLAS_NUM_THREADS=1 XLA_FLAGS=--xla_cpu_multi_thread_eigen=false
cd "$(dirname "$0")" && mkdir -p results
python3 identity.py > results/identity.txt &
(for m in sirs seirs sairs; do python3 check_v.py $m 1; done; for m in sirs seirs; do python3 check_v.py $m 2 control; done; python3 check_v.py outside 1) > results/check_v.txt &
python3 city_inequality.py 3 > results/city_inequality.txt &
(python3 simulate.py stages20 1 1; python3 simulate.py seirs 1 100; python3 simulate.py outside 1 200) > results/simulate.txt &
wait
(python3 instability.py stages20 1 1; python3 instability.py seirs 1 1; python3 instability.py seirs 2 1; python3 instability.py sairs 1 1) > results/instability.txt &
(python3 forced_city.py sirs 24 1 0.3; python3 forced_city.py seirs 24 1 0.03; python3 forced_city.py seirs 24 1 0.3; python3 forced_city.py seirs 24 1 3) > results/forced_city.txt &
python3 forced_city.py stages20 6 1 0.2 > results/forced_city_control.txt &
wait
