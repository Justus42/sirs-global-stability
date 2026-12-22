#!/bin/sh
# Reproduces results/ in about one minute on 4 cores.  Needs numpy, scipy, sympy.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
cd "$(dirname "$0")" && mkdir -p results
$PY three_stages.py > results/three_stages.txt
$PY two_cities.py > results/two_cities.txt
$PY two_stage_proof.py > results/two_stage_proof.txt &
$PY threshold.py > results/threshold.txt &
$PY simulate.py > results/simulate.txt &
$PY network.py v > results/network_v.txt &
wait
$PY network.py ring > results/network_ring.txt &
for a in "1 2" "2 2" "3 2" "1 3" "2 3" "1 4"; do
  $PY network.py search $a > "results/search_$(echo $a | tr ' ' '_').txt" &
done
wait
cat results/search_?_?.txt > results/network_search.txt && rm results/search_?_?.txt
