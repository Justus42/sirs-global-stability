#!/bin/sh
# about one minute; output goes to results/
cd "$(dirname "$0")" && mkdir -p results
for m in ord equal closed outside; do python3 check_v.py $m 25 > results/$m.txt & done; wait
for m in ord equal closed; do python3 check_v.py $m 12 control > results/${m}_control.txt & done; wait
cat results/*.txt
