#!/bin/sh
# needs numpy, scipy, sympy, jax (used: numpy 2.5.3, scipy 1.18.1, jax 0.12.2). About 5 minutes on 4 cores.
set -e
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 identities.py > results/identities.txt
python3 stationary.py > results/stationary.txt
python3 necessity.py > results/necessity.txt
python3 chain3_control.py > results/chain3_control.txt
(python3 network_sim.py control 40; python3 network_sim.py mix 1500; python3 network_sim.py two 1500
 python3 network_sim.py control 40 low; python3 network_sim.py mix 1500 low; python3 network_sim.py two 1500 low) > results/network_sim.txt
(for b in -0.95 -0.7 0; do python3 kernel_attack.py $b 40 20; done) > results/kernel_attack.txt
