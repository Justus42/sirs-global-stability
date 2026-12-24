#!/bin/sh
# Independent check of PR 182.  Usage: sh run_all.sh <checked folder verallgemeinerung/einpendeln-wellen>.  About two minutes on 4 cores.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
mkdir -p results
for s in one_city later_peaks vaccine_duration formula2 networks chain second_reading; do $PY $s.py > results/$s.txt & done; wait
$PY hidden_peak.py > results/hidden_peak.txt 2>/dev/null &
$PY theorem2.py 1 mutual > results/theorem2_mutual.txt &
$PY theorem2.py 2 one-way > results/theorem2_one_way.txt &
$PY theorem2.py 3 mutual-highnu > results/theorem2_high_nu.txt &
wait
$PY oneway_control.py "$1" > results/oneway_control.txt
