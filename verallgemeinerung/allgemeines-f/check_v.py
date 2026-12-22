"""V' of the theorem, computed from the vector field, never from the formula in the proof.

  python3 check_v.py KIND SEED SECONDS      KIND: closed, equal, D, notD, wrongK (control: weight K replaced by K/2)
States fill the limit region (total of each city <= 1; equal death rates or closed: total = 1) and are then improved by a local search.
"""
import sys
import time
import numpy as np
from common import balance, equilibrium, network, rates, rho, saturation, susceptibility


def make(rng, kind):
    n = rng.integers(1, 5)
    par = rates(rng, n, {"wrongK": "equal"}.get(kind, kind))
    a, r, d, g, dl = par
    x, y, z, J = equilibrium(rng, par)
    share, f, G = network(rng, n), susceptibility(rng, x), saturation(rng, y)
    fs = f(x)
    s = a if kind in ("closed", "equal", "wrongK") else rho(r, d, g, dl)
    lam = dl / (d - s)
    K = (d - s) / (r + d - s) * (.5 if kind == "wrongK" else 1)
    open_ = (s - a) > 1e-9 * a
    c = balance(share) / J

    def ratio(u):
        """u in [0,1]^(3n) -> V'/sum of absolute parts."""
        u = u.reshape(3, n)
        X = np.maximum(u[0] ** 2 if kind == "D" else u[0], 1e-9)
        tot = X + (1 - X) * np.where(open_, np.sqrt(u[2]), 1)   # rho = a: total 1
        Y = np.maximum((tot - X) * u[1], 1e-12)
        Z = np.maximum(tot - X - Y, 0)
        Jn = f(X) / fs * (share @ G(Y)) * J
        dx, dy, dz = a * (1 - X) - Jn + dl * Z, Jn - r * Y, g * Y - d * Z
        th = lambda t: 1 - fs / np.maximum(f(t), 1e-300)
        parts = [(1 - K) * th(X) * dx, (1 - y / Y) * dy]
        if open_.any():
            with np.errstate(all="ignore"):
                eta = x + s / (s - a) * (X - x + Y - y + lam * (Z - z))
                w = K * r * (s - a) / s ** 2
                dm = s / (s - a) * (dx + dy + lam * dz)
                # th may be extended below the smallest x of the solution by a constant
                t3 = w * th(np.maximum(eta, X.clip(max=x))) * dm
            parts.append(np.where(open_, t3, 0))
        parts = np.array(parts) * c
        return parts.sum() / (np.abs(parts).sum() + 1e-300)
    return n, ratio


def main():
    kind, seed, secs = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    rng = np.random.default_rng(seed)
    t0, nets, bad, worst = time.time(), 0, 0, -1.0
    while time.time() - t0 < secs:
        n, ratio = make(rng, kind)
        best, u = max(((ratio(u), tuple(u)) for u in rng.random((40, 3 * n))), key=lambda t: t[0])
        u, sig = np.array(u), .2
        for _ in range(250):
            w = np.clip(u + sig * rng.normal(size=3 * n) * (rng.random(3 * n) < .5), 0, 1)
            new = ratio(w)
            if new > best:
                best, u, sig = new, w, sig * 1.3
            else:
                sig *= .97
        nets += 1
        bad += best > 1e-7
        worst = max(worst, best)
    print(f"{kind:7s} seed {seed}: {nets} networks, V' > 0 found in {bad}, largest V'/scale {worst:.2e}")


main()
