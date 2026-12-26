#!/bin/sh
# numpy, scipy, sympy, mpmath, jax (CPU). Under a minute on 4 cores.
cd "$(dirname "$0")"; mkdir -p results; export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 XLA_FLAGS=--xla_cpu_multi_thread_eigen=false
python3 exact_example.py > results/exact_example.txt & python3 single_pulse.py > results/single_pulse.txt & wait
python3 gradual_local.py > results/gradual_local.txt &
python3 convex_attack.py > results/convex_attack.txt
wait
: > results/joint_attack.txt
for a in "8 3 0 24" "14 2 0 20" "10 2 0.15 16"; do python3 joint_attack.py $a >> results/joint_attack.txt; done
python3 random_runs.py ${1:-500} > results/random_runs.txt
