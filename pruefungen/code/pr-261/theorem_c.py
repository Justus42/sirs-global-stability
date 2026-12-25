"""Random float check of theorems C and D of PR 261 with the flow of dynamics.py (hint only):
Phi must fall for b = w*beta, beta non-decreasing, any g (also w = 0 at some ages, also w = 0
at every age with arbitrary b), and for arbitrary rates as long as J * int b <= 1.
Control: arbitrary b with g >> w must sometimes give a rising Phi."""
import numpy as np
from dynamics import DT, N, out


def steps(rng, lo, hi, zero=0.0):
    k = rng.integers(2, 8)
    v = np.exp(rng.uniform(np.log(lo), np.log(hi), k)) * (rng.random(k) >= zero)
    return v[np.searchsorted(np.sort(rng.integers(0, N, k - 1)), np.arange(N), "right")]


rng = np.random.default_rng(261)
worst = dict(C=-9.0, SIR=-9.0, D=-9.0, control=-9.0)
for _ in range(400):
    g, h = steps(rng, .1, 100, .2), steps(rng, 1e-3, 1, .4)
    if not h.any():
        continue
    for name in worst:
        w = np.zeros(N) if name == "SIR" else steps(rng, .05, 30, .2 if name != "control" else 0)
        b = steps(rng, 1e-3, 100, .3)
        if name == "C":
            b = w * np.sort(steps(rng, 1e-3, 100, .3))
        if name == "control":
            # long low exposure, one strong pulse, pause, then the ages that transmit
            g, w, h = np.full(N, 33.0), np.full(N, 0.33), np.where(np.arange(N) >= 290, 1.0, 0.0)
            b = np.where(np.arange(N) < 180, rng.uniform(.1, 1), 0.0)
            b[180:182] = np.exp(rng.uniform(5, 9))
            b[290:] = rng.uniform(.01, .1)
        B = b.sum() * DT
        grid = np.exp(np.linspace(-6, 0 if name == "D" else 6, 40)) / max(B, 1e-12)
        p = np.array([out(J, b, g, w, h) / J for J in grid])
        if B > 0 and p[0] > 1e-9:
            # H = J*Phi below 1e-9 is rounding noise of s = 1 - i - r and is not judged
            ok = (p * grid)[:-1] > 1e-9
            if ok.any():
                worst[name] = max(worst[name], np.max((np.diff(p) / p[:-1])[ok]))
for name, v in worst.items():
    print(f"{name:8} largest relative rise of Phi between grid points: {v:+.2e}")
