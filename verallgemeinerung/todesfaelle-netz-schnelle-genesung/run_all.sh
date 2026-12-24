#!/bin/sh
# about one minute on four cores
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir -p results
python3 identities.py > results/identities.txt &
python3 city.py 1 2500 > results/city_1.txt &
python3 city.py 2 2500 > results/city_2.txt &
python3 network.py 3 80 simulate > results/network_simulated.txt &
wait
for t in P H sigma; do python3 city.py 3 1200 $t > results/city_without_$t.txt & done
wait
for t in M vacc; do python3 city.py 3 1200 $t > results/city_without_$t.txt & done
wait
python3 network.py 1 700 > results/network_1.txt &
python3 network.py 2 700 > results/network_2.txt &
python3 network.py 1 700 noU > results/network_noU.txt &
wait
