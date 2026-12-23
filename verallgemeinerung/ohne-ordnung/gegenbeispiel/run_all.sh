#!/bin/sh
# about 20 minutes; run from this directory
set -e
export OMP_NUM_THREADS=2
python3 wave.py start
python3 limit_proof.py results/start_n200.npz 200 39.9 0.5694 700 | tee results/limit_proof_K700.txt
python3 limit_proof.py results/start_n200.npz 200 39.9 0.5694 800 | tee results/limit_proof_K800.txt
python3 limit_proof.py results/start_n200.npz 200 39.9 0.5694 700 1e-6 | tee results/limit_proof_control.txt   # must report: no radius works
python3 explicit_rates.py results/constants_K700.json 1e-20 | tee results/explicit_K700.txt
python3 explicit_rates.py results/constants_K800.json 1e-20 | tee results/explicit_K800.txt
python3 check_pointwise.py | tee results/check_pointwise.txt
python3 wave.py eps | tee results/eps.txt
python3 wave.py mild | tee results/mild.txt
python3 simulate.py n400 0 1 0 1 > results/rates_n400.txt
python3 simulate.py eps1e-6 0 1 0 1 > results/rates_eps1e-6.txt
python3 conditions.py | tee results/conditions.txt
python3 simulate.py n400 3 4e-5 0 1 | tee results/sim_n400_dt4e-5.txt
