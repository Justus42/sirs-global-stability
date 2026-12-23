"""Task 4, simulation part: start on the wave, but with changed death rates of M, up to and beyond condition (Z).

The start is the wave relative to the equilibrium of the CHANGED rates. Usage: zcontrol.py infected|susceptible steps periods factor...
"""
import subprocess
import sys

import mpmath as mp

from common import BUILD, scales, write_params
from model import conditions, equilibrium, load

mp.mp.dps = 40
path, steps, periods = sys.argv[1:4]
n, M0, C, wM, wC = load()
jobs = []
for f in sys.argv[4:]:
    M = dict(M0)
    if path == "infected":
        M["muI"] *= mp.mpf(f)
        M["muR"] *= mp.mpf(f)
    else:
        M["muS"] /= mp.mpf(f)
    eq = equilibrium(M, C, wM, wC)
    p = f"{BUILD}/z_{path}_{f}.txt"
    write_params(p, n, M, C, wM, wC, scales(eq))
    z = conditions(M, eq["M"][0], eq["M_F"])
    zc = conditions(C, eq["C"][0], eq["C_F"])
    head = (f"{path} factor {f}: M muS/(2 q1) = {mp.nstr(z['Z'], 5)}, (B) ratio {mp.nstr(z['B'], 4)}; "
            f"C (B) ratio {mp.nstr(zc['B'], 5)}; R0 {mp.nstr(1 / mp.sqrt(eq['M'][0] * eq['C'][0]), 5)}")
    jobs.append((head, subprocess.Popen([f"{BUILD}/sim", "sdirk", p, f"{BUILD}/wave_start.txt", steps, periods, "/dev/null",
                                         str(float(periods) / 10)], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)))
for head, j in jobs:
    out = j.communicate()[0].splitlines()
    print(head)
    print("   t: max |state/equilibrium - 1|  ", "  ".join(f"{float(l.split()[0]):g}: {float(l.split()[4]):.2e}" for l in out), flush=True)
