#!/bin/sh
# Everything takes about 1.5 hours on four cores, most of it in the long runs. Run from this directory.
# Needs g++ with libquadmath, Python 3, numpy >= 2, scipy, mpmath. Binaries and large files go to $BUILD.
set -e
export BUILD="${BUILD:-/tmp/pr135-build}" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir -p "$BUILD" results
g++ -O3 -march=native -fopenmp -o "$BUILD/flow" flow.cpp -lquadmath
g++ -O3 -march=native -o "$BUILD/sim" sim.cpp -lquadmath
python3 check_rates.py > results/check_rates.txt
python3 shoot.py start > results/shoot_start.txt
python3 fourier.py given 1024 2048 4096 > results/fourier_given.txt
python3 fourier.py cosine 512 1024 2048 > results/fourier_cosine.txt
python3 compare.py given_1024 given_2048 given_4096 cosine_1024 cosine_2048 > results/compare.txt
python3 floquet.py > results/floquet.txt
python3 control.py infected 1024 400 > results/control_infected.txt
python3 control.py susceptible 1024 150 > results/control_susceptible.txt
python3 floquet_of.py "$BUILD/branch_infected_1.npz" > results/floquet_wave2.txt
{
    python3 zcontrol.py infected 20000 40 1.3 2
    python3 zcontrol.py infected 5000 60 10 1000
    python3 zcontrol.py infected 5000 400 1200000
    python3 zcontrol.py susceptible 5000 60 10 1000 1200000
} > results/zcontrol.txt
python3 limit_ring.py > results/limit_ring.txt
python3 eps_wave.py 1024 1e-7 1e-6 3e-6 5e-6 7e-6 8.5e-6 1e-5 1.2e-5 1.4e-5 > results/eps_wave.txt
python3 longrun.py given_rk4_600000 given_sdirk_40000 given_sdirk_20000
python3 longrun.py noise_1e-2 noise_1e-4 near_eq
