#!/bin/sh
# Rebuilds results/.  Needs numpy, scipy, python-flint, mpmath, jax.  About four minutes on four cores.  PY = python to use.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; R=results; mkdir -p $R
$PY certify_arb.py > $R/certify_arb.txt; $PY certify_steps.py > $R/certify_steps.txt; $PY direct.py > $R/direct.txt; $PY between.py > $R/between.txt
export PROCS=1
{ for a in "6 6 0" "12 4 0" "24 2 0" "12 4 .05"; do $PY one_pulse.py $a & done; wait; } | sort > $R/one_pulse.txt
{ $PY many_pulses.py fixed gamma:1 gamma:1.25 & $PY many_pulses.py fixed gamma:1.5 gamma:2 & $PY many_pulses.py fixed sirs:1.5 sirs:5 & $PY many_pulses.py fixed triangle mix gamma:6 & wait; } | sort > $R/many_fixed.txt
{ $PY many_pulses.py joint 16 32 star peak 0 8 & $PY many_pulses.py joint 16 32 long peak 0 8 & $PY many_pulses.py joint 12 48 star peak 0 8 & $PY many_pulses.py joint 16 32 star peak .05 8 & wait
  $PY many_pulses.py joint 16 32 star free 0 8 & $PY many_pulses.py joint 16 32 long free 0 8 & $PY many_pulses.py joint 24 48 star peak 0 4 & $PY many_pulses.py joint 12 36 star free .05 8 & wait; } | sort > $R/many_joint.txt
{ for a in "8 1e2 .1" "8 1e4 .1" "8 1e6 .1" "12 1e2 .1"; do $PY long_tail.py $a & done; wait; for a in "8 1e8 .1" "12 1e4 .1" "8 1e11 .03"; do $PY long_tail.py $a & done; wait; } > $R/long_tail.txt
