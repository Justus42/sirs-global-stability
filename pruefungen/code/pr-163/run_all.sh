#!/bin/sh
# Own programs of the reviewer of pull request 163.  About two minutes on 4 cores; the case numbers in nets.txt depend on speed (fixed time budget).  Needs numpy, scipy, python-flint, g++.
set -e
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}; cd "$(dirname "$0")"; mkdir -p results; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for s in exponential_with_births exact_count better_example ring4 ring_full theorem1 nets report; do $PY $s.py > results/$s.txt; done
$PY bistable.py 2 10 50 0 > results/bistable_theorem3.txt &
$PY bistable.py 2 9 52 0 > results/bistable_figure.txt &
$PY bistable.py 1.28 6 380 0 > results/bistable_flu_cv41.txt &
$PY bistable.py 3 16 52 0 > results/bistable_r3.txt &
wait
g++ -O3 -ffast-math -o "$t/sims" sims.cpp; g++ -O3 -o "$t/big" big.cpp
xargs -P 4 -L 1 "$t/sims" < sims_jobs.txt | sort > results/sims.txt
printf '1\n2\n3\n4\n' | xargs -P 4 -I{} "$t/big" {} 60 | sort > results/big.txt
# --- second round, head 216cd16: about five more minutes ---
for s in exact_new_example vaccine_curve; do $PY $s.py > results/$s.txt; done
g++ -O3 -march=native -ffast-math -fopenmp -o "$t/waves" waves.cpp; w="$t/waves"
{ for p in 0 0.023255813953488372 0.03571428571428571; do $w starts 3 52 16 $p 5000 1; done; for T in 52 380; do $w starts 8.2 $T 100 0 300 22; done
  echo "-- K varied, R0=3, p=0"; $w kscan; echo "-- R0 varied, K=16, p=0"; $w rscan; $w follow 2.8 3.0 200 52 16 0; $w follow 5 8.2 320 52 100 0; $w follow 5 8.2 320 380 100 0
  echo "-- vaccination lowered or stopped"; $w ramp; } > results/waves.txt
$w efforts 0 12 4 > results/waves_efforts.txt
sed -i 's/np.float64(\([0-9.]*\))/\1/g' results/*.txt
