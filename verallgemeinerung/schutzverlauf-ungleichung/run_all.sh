#!/bin/sh
# about one minute on four cores; needs gcc and numpy
cd "$(dirname "$0")" || exit 1
B=$(mktemp -d)
python3 inequality_check.py > results/inequality_check.txt
gcc -O3 -march=native -ffast-math -o "$B/wave_sim" wave_sim.c -lm
for a in "12 1e6 .1 .02 400 1200 .0446 1e-6" "4 1e6 .1 .02 400 1200 .0333 1e-6" \
         "4 1e4 .1 .02 400 1200 .0333 1e-6" "4 1 .1 .02 400 1200 .0333 1e-6"; do
  "$B/wave_sim" $a > "$B/$(echo "$a" | tr ' ' _)" &
done
wait
: > results/wave_sim.txt
for f in "$B"/*_*_*; do
  echo "R Aw w sigma N periods shift floor = $(basename "$f" | tr _ ' ')" >> results/wave_sim.txt
  cat "$f" >> results/wave_sim.txt
done
rm -r "$B"
