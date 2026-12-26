#!/usr/bin/env bash
# Independent checks for PR 319 (reviewer's programs), output to results/. Needs numpy, scipy, sympy, mpmath.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p results
python3 elgart.py          > results/elgart.txt        # exact counterexample to the conjecture in arXiv 2109.05605
python3 theorem_e.py       > results/theorem_e.txt     # formula (4) and enclosed zeros
python3 stage_models.py    > results/stage_models.txt  # finite stage models for theorems A, E, F
python3 age.py             > results/age.txt           # theorems B and C
python3 conjecture.py      > results/conjecture.txt    # counterexample to part (b) of the conjecture in SATZ.md, section 7
python3 no_vaccination.py  > results/no_vaccination.txt # same curve without any vaccination
python3 any_interval.py 32 > results/any_interval.txt  # search over arbitrary interval distributions
python3 control_any.py     > results/control_any.txt   # positive control for that search
