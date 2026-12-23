#!/bin/sh
# Reproduces results/ (except the searches) in about a minute on 4 cores.  Needs numpy, scipy, sympy.
# "sh run_all.sh search" repeats the searches instead (needs jax, about 3 minutes).
export OPENBLAS_NUM_THREADS=1
export XLA_FLAGS="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
P=${PYTHON:-python3}
cd "$(dirname "$0")" && mkdir -p results
if [ "$1" = search ]; then
  $P search.py chain4 50 1 > results/search_chain4.txt &
  $P search.py chain2 50 1 > results/search_chain2.txt &
  wait
  for s in 1 2; do
    $P search.py short 100 $s > results/search_short_$s.txt &
    $P search.py early 100 $s > results/search_early_$s.txt &
  done
  wait
  exit
fi
$P symbolic.py > results/symbolic.txt &
$P steps.py > results/steps.txt &
$P coverage.py > results/coverage.txt &
$P inequality.py > results/inequality.txt &
wait
$P inequality.py extended > results/inequality_extended.txt &
for s in 1 2 3; do $P network.py $s 150 > results/network_$s.txt & done
wait
for s in 1 2 3; do $P network.py $s 150 extended > results/network_extended_$s.txt & done
wait
