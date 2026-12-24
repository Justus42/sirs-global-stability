#!/bin/sh
# Reviewer's programs for pull request 219. Needs numpy and scipy, about a minute and a half on four cores.
# WAVE: state.npz (since 3e7df4e: state_net.npz) as written by the author's wave.py; it is only the start of the search in beispiel.py.
cd "$(dirname "$0")" || exit 1
WAVE=${1:?usage: run_all.sh state.npz}; A=../../../verallgemeinerung/todesfaelle-netz-luecken; Z=../../../verallgemeinerung/ohne-ordnung/grenzuebergang; P=${PYTHON:-python3}
export OPENBLAS_NUM_THREADS=1; mkdir -p results
$P lemma1.py > results/lemma1.txt & $P schnell.py > results/schnell.txt & $P gleichgewicht.py $A/net.json > results/gleichgewicht.txt &
$P stadt.py 1 2000 > results/stadt_1.txt & wait
$P stadt.py 2 2000 > results/stadt_2.txt & for c in noS nofilter badF; do $P stadt.py 3 300 $c > results/stadt_$c.txt & done; wait
for s in 1 2 3 4; do $P netze.py $s 40 > results/netze_$s.txt & done; wait
export OPENBLAS_NUM_THREADS=4
$P beispiel.py $A/net.json "$WAVE" > results/beispiel.txt && $P roh.py $A/net.json > results/roh.txt
export OPENBLAS_NUM_THREADS=1; for c in 10000 10001 10100 gamma0; do $P ueberschneidung.py $A/net.json wave600.npz $c > results/ueberschneidung_$c.txt & done; wait; export OPENBLAS_NUM_THREADS=4
$P nachlese.py F > results/nachlese_F.txt & for c in case2 case3; do $P nachlese.py $A/net_$c.json wave600.npz > results/nachlese_$c.txt & done; wait
$P grenz.py $Z/wave_start.npy > results/grenz.txt
