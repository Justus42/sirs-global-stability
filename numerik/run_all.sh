#!/bin/sh
# Repeats all results. Controls come first; a failed control stops the run.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 p2_identity.py > results/p2.txt
python3 p4_weights.py controls > results/p4_controls.txt
python3 p5_simulate.py controls > results/p5_controls.txt
python3 p3_critical_state.py > results/p3.txt
python3 p4_weights.py example
python3 p4_crosscheck.py > results/p4_crosscheck.txt
for d in moderate wide slow extreme; do python3 p4_weights.py run 2 $d 2000; done
python3 p4_where.py > results/p4_where.txt
for n in 3 4; do
  for d in moderate wide slow extreme; do python3 p4_weights.py run $n $d 300; done
done
python3 p5_simulate.py failures
# unchanged by the search for weights, about 12 minutes:
if [ "$1" = "--with-random-simulations" ]; then
  for d in moderate wide slow extreme; do python3 p5_simulate.py run $d 1500; done
fi
echo ALLDONE
