#!/bin/sh
# Runs every check of PR 266 again, four at a time (about 3 minutes on 4 cores). usage: sh alles.sh [python]
P=${1:-python3}; cd "$(dirname "$0")"; mkdir -p ergebnisse; export OMP_NUM_THREADS=1
( $P levels.py > ergebnisse/levels.txt; $P lemma.py > ergebnisse/lemma.txt; $P malaria.py > ergebnisse/malaria.txt ) &
( for c in 'wide malaria ranges' 'ranges widened twofold'; do $P dynamics.py "$c" .05; done
  $P dynamics.py 'wide malaria ranges' .025 .2:5,.2:10; for c in 'at most 100-fold' 'Table 1'; do $P dynamics.py "$c" .1; done ) > ergebnisse/dynamics.txt &
( $P search.py ratio 100,60,45,42,41,40,38 7 0; $P search.py ratio 60,42,41,40,36 14 2
  $P search.py ratio 600,250,200,185,172 7 0 bgh; $P search.py ratio 1000,500,350,310,295 7 0 bgw; $P search.py ratio 3000,1200,900,780,740 7 0 gwh ) > ergebnisse/search.txt &
( for a in 'narrow 10' 'narrow 75' 'wide 10' 'wide 75' 'resp 10'; do $P boxes.py $a 0; done; $P smooth.py .25 10 0; $P smooth.py .5 10 0 ) > ergebnisse/boxes.txt &
wait
