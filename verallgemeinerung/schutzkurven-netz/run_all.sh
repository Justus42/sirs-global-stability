#!/bin/sh
# Reproduces results/ in about 25 minutes on 4 cores.  verify.py (seconds) needs numpy and g++, the rest scipy and sympy.
# If Python runs in safe-path mode, set PYTHONPATH to this folder.
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}
cd "$(dirname "$0")" && mkdir -p results
$PY verify.py > results/verify.txt
$PY small_waves.py > results/small_waves.txt
$PY stage_attack.py > results/stage_attack.txt
$PY stage_attack.py -0.2 > results/stage_attack_control.txt
for m in 0.02 0.05 0.15 0.4 1.0; do echo "margin $m"; $PY kernel_attack.py $m 40 | cut -c1-240; done > results/margin_attack.txt
