#!/bin/sh
# about half a minute; needs g++ and requirements.txt
set -e
cd "$(dirname "$0")"
python3 rigorous.py > results/rigorous.txt
python3 wave_check.py > results/wave_check.txt
bin=$(mktemp); g++ -O2 -o "$bin" simulate.cpp
{
  # c H eta rho R0 off Tend control N start
  "$bin" 1.945 .3445 .01 2000 2 .01 2400 0 1000 0
  "$bin" 1.945 .3445 .01 2000 2 .01 2400 0 4000 0
  "$bin" 1.945 .3445 .01 2000 2 .01 2400 1 1000 0
  "$bin" 1.945 .3445 .01 2000 2 .001 8000 0 1000 1
  "$bin" 1.945 .3445 .01 2000 2 .001 8000 1 1000 1
  "$bin" .25 .5 .05 10000 1.05 .1 6400 0 1000 0
  "$bin" .25 .5 .05 10000 1.05 .1 6400 1 1000 0
  "$bin" .25 .5 .05 10000 1.05 .001 6400 0 1000 1
  "$bin" .25 .5 .05 10000 1.05 .001 6400 1 1000 1
} > results/simulate.txt
rm -f "$bin"
