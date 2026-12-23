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
sed -i 's/np.float64(\([0-9.]*\))/\1/g' results/*.txt
