#!/bin/sh
# Runs everything (about 2 minutes on 4 cores); PY = python with numpy and scipy
PY=${PY:-python3}; export OPENBLAS_NUM_THREADS=1; mkdir -p results; R=results
($PY certify.py M10 M5 M2 "contrast 3, 10 years" "contrast 9, 2 years" > $R/certify_1.txt) &
($PY certify.py "b constant, step H 1-10-1" "b constant, step H 1-20-1" "b constant, Lipschitz H" "variant K, h constant, g 104-26-104" "b = h" > $R/certify_2.txt) &
($PY certify.py "contrast 7, 2 years" "contrast 11/4, 10 years" > $R/certify_3.txt) &
(for x in limit robust contacts groups; do $PY checks.py $x > $R/$x.txt; done) &
wait
(for x in M10 M5 M2; do $PY simulate.py $x near; done > $R/simulate_near.txt) &
(for x in M10 M5 M2; do $PY simulate.py $x far; done > $R/simulate_far.txt) &
(for x in bconst K; do $PY simulate.py $x near; done > $R/simulate_counterexamples.txt) &
$PY checks.py same > $R/same.txt &
wait
$PY checks.py variantK > $R/variantK.txt &
$PY condition2.py 5 grow 45 > $R/condition2_grow.txt &
$PY condition2.py 1 flat 45 > $R/condition2_flat.txt &
$PY condition2.py 2 free 45 > $R/condition2_control.txt &
wait
$PY contrast.py 3 10 3 45 1 > $R/contrast_10y.txt &
$PY contrast.py 3 2 8 45 1 > $R/contrast_2y.txt &
wait
$PY ramps.py > $R/ramps.txt
