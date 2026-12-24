"""model.py (Laplace transforms, zeros counted) against stages.py (matrix eigenvalues), and the step size of simulate.cpp.
Usage: checks.py SIM_BINARY"""
import subprocess, sys
import numpy as np
from model import City
from stages import Stages


if __name__ == "__main__":
    print("1. Laplace transforms against eigenvalues of the stage model")
    rng = np.random.default_rng(1)
    worst, bad, uns, cases = 0, 0, 0, 0
    for t in range(80):
        kx, kv = int(rng.integers(1, 17)), int(rng.choice([1, 4, 9, 16, 25, 36]))
        R0, T, DI = rng.uniform(1.5, 5), rng.uniform(200, 700), rng.uniform(4, 12)
        M = T * rng.uniform(1, 2.5)
        c = City(R0, T, kx ** -.5, infectious=DI, h=0.25, cv=kv ** -.5)
        e = c.equilibrium(M)
        if e is None:
            continue
        cases += 1
        nz, lead = c.stability(e)
        s = Stages('reset', T, kx, kv, DI)
        q = s.equilibrium(R0, M)
        y, ev = q['y'], s.eigen(q)
        ne = int((ev.real > 0).sum())
        uns += ne > 0
        if abs(nz - ne) > 0.1: bad += 1
        near = abs(ev - lead).min()
        if ne: worst = max(worst, abs(ev[np.argmax(ev.real)].real - lead.real))
        if t < 6 or abs(nz - ne) > .1:
            print(f"  kx={kx} kv={kv} R0={R0:.2f}: y {e['y']:.7f} / {y:.7f}, zeros {nz:.2f} / {ne}, lead {lead:.6f}, distance {near:.1e}")
    print(f"  cases {cases}, with instability {uns}, disagreements in the count {bad}, largest error of the growth rate there {worst:.1e} per day")
    print("   the same for the cases with purely random loss of protection (cx = 1) from the grid, kv = 100")
    for R0, T, D in ((2, 365, .5), (2, 730, .25), (3, 730, .5)):
        c = City(R0, T, 1, cv=.1, h=0.25); e = c.for_doses(D / 365); nz, lead = c.stability(e)
        s = Stages("reset", T, 1, 100); q = s.for_doses(R0, D / 365); ev = s.eigen(q); l = ev[np.argmax(ev.real)]
        print(f"  R0={R0} T={T} doses/yr={D}: infected {100*e['y']:.5f} / {100*q['y']:.5f} %, zeros {nz:.2f} / {(ev.real > 0).sum()}, "
              f"growth {lead.real:.3e} / {l.real:.3e}, period {2*np.pi/lead.imag:.1f} / {2*np.pi/abs(l.imag):.1f} d, interval {e['M']:.0f} d")

    print("2. step size of the simulation (R0 = 3, T = 365, cx = 0.5, interval 569 d, cv 0.1): mean %, peak %, period d")
    sim = sys.argv[1] if len(sys.argv) > 1 else "./simulate"
    for h, start in ((1, "0.01 1"), (.5, "0.01 1"), (.25, "0.01 1"), (.5, "0.0001 0")):
        v = subprocess.run([sim], input=f"x 3 365 .5 7 569 .1 {h} 240 {start} 0 0\n", text=True, capture_output=True).stdout.split()
        print(f"  h={h} start {start}: {100*float(v[1]):.3f} {100*float(v[2]):.3f} {v[7]}")
