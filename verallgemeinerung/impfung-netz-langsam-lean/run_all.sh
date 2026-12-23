#!/bin/sh
# Numerical checks of the smooth storage function. Under a minute.
cd "$(dirname "$0")" || exit 1
for i in 1 2; do
  python3 smooth.py city "$i" > "results/city_$i.txt" &
  python3 smooth.py network "$i" > "results/network_$i.txt" &
done
wait
