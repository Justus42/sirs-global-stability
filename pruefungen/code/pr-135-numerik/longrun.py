"""Task 3 and 5: long runs of the full ring with sim.cpp.  Usage: longrun.py NAME...

given_*:  the given start values;  noise_*: the wave (shoot.py) with independent random relative changes;
near_eq:  equilibrium with random relative changes of up to 30 percent.
Left the wave = the first time at which the height max - min of y_M/y* differs by more than 0.05 from the start.
"""
import os
import subprocess
import sys

import mpmath as mp
import numpy as np

from common import BUILD, read_state, setup, start_state, write_state

mp.mp.dps = 40
RUNS = {  # name: integrator, steps per unit time, periods
    "given_rk4_600000": ("rk4", 600000, 200),
    "given_sdirk_40000": ("sdirk", 40000, 165),
    "given_sdirk_20000": ("sdirk", 20000, 200),
    "noise_1e-2": ("sdirk", 20000, 90),
    "noise_1e-4": ("sdirk", 20000, 110),
    "near_eq": ("sdirk", 20000, 90),
}
P, params = setup()
rng = np.random.default_rng(20261223)
jobs = []
for name in sys.argv[1:]:
    kind, spu, per = RUNS[name]
    old = f"{BUILD}/out_{name}.txt"
    if os.path.exists(old) and os.path.getsize(old) and np.loadtxt(old)[-1, 0] >= per:
        jobs.append((name, None))  # finished earlier, only summarise again
        continue
    if name.startswith("given"):
        X = start_state(P[-1])
    elif name == "near_eq":
        X = [mp.mpf(1 + v) for v in rng.uniform(-0.3, 0.3, 6 * P[0])]
    else:
        X = [x * mp.mpf(1 + v) for x, v in
             zip(read_state(f"{BUILD}/wave_start.txt"), float(name.split("_")[1]) * rng.uniform(-1, 1, 6 * P[0]))]
    st = f"{BUILD}/run_{name}.txt"
    write_state(st, X)
    with open(f"{BUILD}/out_{name}.txt", "w") as f:
        jobs.append((name, subprocess.Popen([f"{BUILD}/sim", kind, params, st, str(spu), str(per), "/dev/null", "0.25"],
                                            stdout=f, stderr=subprocess.DEVNULL)))
for name, j in jobs:
    if j:
        j.wait()
    d = np.loadtxt(f"{BUILD}/out_{name}.txt")
    d = d[d[:, 0] <= RUNS[name][2]]
    h = d[:, 1] - d[:, 2]
    off = np.nonzero(abs(h - h[0]) > 0.05)[0]
    with open(f"results/long_{name}.txt", "w") as f:
        f.write(f"{name}: {RUNS[name]}, left the wave at t = {d[off[0], 0] if len(off) else 'never'}\n")
        f.write("t  max y_M/y*  min y_M/y*  mean y_M/y*  max|state/eq - 1|  smallest state/eq\n")
        for r in d[::20]:
            f.write(f"{r[0]:g}  {r[1]:.9f}  {r[2]:.9f}  {r[3]:.9f}  {r[4]:.3e}  {r[5]:.3e}\n")
    print(open(f"results/long_{name}.txt").readline().strip(), flush=True)
