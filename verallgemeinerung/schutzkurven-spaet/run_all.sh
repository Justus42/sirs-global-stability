#!/bin/sh
# needs numpy, scipy, sympy, numba (used: numba 0.68.1). A few minutes on 4 cores.
set -e
cd "$(dirname "$0")"; mkdir -p results; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 two_states.py > results/two_states.txt & python3 hazard_rule.py > results/hazard_rule.txt &
python3 networks.py states3 40 1 > results/networks_states3.txt & python3 networks.py steep 40 1 > results/networks_steep.txt & wait
for s in 1 2; do python3 networks.py states 500 $s > results/networks_states_$s.txt & python3 networks.py rule 400 $s > results/networks_rule_$s.txt & done; wait
for s in 1 2; do python3 city_attack.py 2 200 $s > results/city_attack_rule_$s.txt & done
python3 city_attack.py 4 60 1 > results/city_attack_control.txt & python3 city_attack.py 2.5 60 1 > results/city_attack_control_near.txt & wait
