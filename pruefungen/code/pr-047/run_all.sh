#!/bin/sh
# Reproduces results.txt in about two minutes on 4 cores.  Needs numpy, scipy, sympy, mpmath.
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
T=$(mktemp -d)
run() { name=$1; shift; { echo "== $*"; python3 "$@"; echo; } > "$T/$name" 2>&1; }
run 1 three_stages_exact.py &
(run 2 two_stage_symbolic.py; run 3a two_stage_attack.py ineq) &
(run 3b two_stage_attack.py cases; run 3c two_stage_attack.py network; run 3d two_stage_attack.py spectrum) &
(run 4a two_city_exact.py; run 4b two_city_scan.py; run 5a network_role.py example; run 5b network_role.py scan; run 6 trajectories.py) &
wait
cat "$T"/* > results.txt
rm -r "$T"
