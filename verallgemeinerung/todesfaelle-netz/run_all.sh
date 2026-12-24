#!/bin/sh
# about two minutes on four cores
cd "$(dirname "$0")" || exit 1
mkdir -p results
python3 identities.py > results/identities.txt &
python3 steps.py 1 > results/steps_1.txt &
python3 steps.py 2 > results/steps_2.txt &
python3 attack.py 1 > results/attack_1.txt &
wait
python3 attack.py 2 > results/attack_2.txt &
python3 attack.py 1 old > results/attack_old.txt &
python3 network.py 1 > results/network_1.txt &
python3 network.py 2 > results/network_2.txt &
wait
python3 network.py 1 noU > results/network_noU.txt &
python3 city.py 1 > results/city_1.txt &
python3 city.py 2 > results/city_2.txt &
wait
python3 city.py 1 zero > results/city_zero.txt &
python3 city.py 1 half > results/city_half.txt &
wait
