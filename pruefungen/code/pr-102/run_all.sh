#!/bin/sh
# about three minutes on four cores; needs numpy, scipy, sympy, numba, python-flint
cd "$(dirname "$0")" && mkdir -p results
python3 exact.py > results/exact.txt & python3 limit_interval.py > results/limit_interval.txt &
python3 pointwise.py zero 35 > results/pointwise_zero.txt & python3 pointwise.py three 35 > results/pointwise_three.txt & wait
python3 pointwise.py zero 10 zero > results/control_zero.txt & python3 pointwise.py three 15 noU > results/control_noU.txt &
python3 pointwise.py three 15 noB > results/control_noB.txt & python3 attack.py eig 15 1 > results/eig.txt & wait
python3 attack.py low 40 2 > results/low.txt & python3 attack.py high 45 3 > results/high_3.txt &
python3 attack.py high 45 4 > results/high_4.txt & python3 b_condition.py > results/b_condition.txt & wait
python3 attack.py eig 5 1 c > results/control_eig.txt & python3 attack.py low 10 2 c > results/control_low.txt &
python3 attack.py high 20 3 c > results/control_high.txt & python3 large_r0.py > results/large_r0.txt & wait
