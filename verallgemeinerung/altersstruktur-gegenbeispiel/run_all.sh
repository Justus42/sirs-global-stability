#!/usr/bin/env bash
# Reproduces results/ (about 2 minutes on 4 cores). Needs requirements.txt.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
python3 check_exact.py > results/check_exact.txt
python3 simple.py > results/simple.txt
python3 constant_g_w.py > results/constant_g_w.txt
python3 original.py > results/original.txt
pids=()
python3 eigenvalues.py simple 0.00128002839118 0.00540980913226 0.630820706469 > results/eigenvalues_simple.txt & pids+=($!)
python3 eigenvalues.py mosq 0.523474041828 2.3218126918 23.2909041088 > results/eigenvalues_mosq.txt & pids+=($!)
python3 simulate_simple.py > results/sim_simple.txt & pids+=($!)
python3 simulate.py 100 mosq > results/sim_mosq_100.txt & pids+=($!)
for p in "${pids[@]}"; do wait "$p"; done
pids=()
python3 simulate.py 200 mosq > results/sim_mosq_200.txt & pids+=($!)
python3 simulate.py 100 none > results/sim_none_100.txt & pids+=($!)
for p in "${pids[@]}"; do wait "$p"; done
