#!/bin/sh
# Reproduces all numbers in pruefungen/pr-056.md (four processes, about a minute). Needs numpy, scipy, sympy.
cd "$(dirname "$0")" && mkdir -p results && export OPENBLAS_NUM_THREADS=1
printf '%s\n' "symbolic.py" "lyap.py A 1" "lyap.py A 2" "lyap.py A 1 control" "lyap.py B 1" "lyap.py B 2" "lyap.py B 1 control" \
  "trajectories.py sim 1" "trajectories.py sim 2" "trajectories.py simB 1" "trajectories.py simB 2" "trajectories.py ext 1" "trajectories.py ext 2" "trajectories.py local 1" "trajectories.py control 0" \
  "open_ineq.py inside 1" "open_ineq.py inside 2" "open_ineq.py outside 1" "open_ineq.py link 1" |
  xargs -P4 -I{} sh -c 'python3 {} > "results/$(echo {} | tr " " _ | sed s/.py//).txt" 2>&1'
cat results/*.txt
