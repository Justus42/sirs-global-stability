#!/bin/sh
# Numerical search in one city, needs jax. About two minutes on four cores.
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1 XLA_FLAGS="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
mkdir -p results
s() { name=$1; shift; python3 search.py "$@" > "results/search_$name.txt" 2>&1; }
s control control 96 96 2000 0 2 &
for k in fast gamma0 good; do s $k $k 96 64 1200 1 1 & done
wait
s near all 96 64 1200 1 1 1 &
for q in 1 6 15; do s ratio$q all 96 64 1200 1 1 1 $q & done
wait
