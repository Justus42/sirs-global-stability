#!/bin/sh
# Needs numpy and scipy. About three minutes on two cores.
# eigene_fassung.lean.txt: copy it to lean/Eigen.lean on the branch of the pull request, run
# `lake env lean Eigen.lean` after the build, and delete the copy.
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1
python3 exact.py
python3 local_search.py
python3 starts.py
python3 trajectories.py 1000 6000 1
python3 trajectories.py 1 40 16
