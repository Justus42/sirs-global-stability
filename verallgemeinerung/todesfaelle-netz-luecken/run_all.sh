#!/bin/sh
# Under a minute on four cores. results/city_long.txt: city.py with seeds 11, 12, 13 and 150 cities each (100 s per seed), not repeated here.
# results/forward_long.txt: forward.py over 300 T, not repeated here either.
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p results
python3 identities.py > results/identities.txt
python3 params.py > results/params.txt
python3 wave.py > results/wave.txt && python3 forward.py 1e-7 5 > results/forward.txt
for s in 1 2; do python3 city.py $s 50 > results/city_$s.txt & done
for c in noS novacc badF; do python3 city.py 3 40 $c > results/city_control_$c.txt 2>/dev/null & done
wait
