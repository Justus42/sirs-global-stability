"""Theorem A: V' computed directly from the model on random networks and states, and compared with the formula in SATZ.md.
Usage: python check_v.py seed [control]      control: V built with the original z instead of the shifted z of SATZ.md."""
import sys
import numpy as np
from model import random_stages, equilibrium, couplings, random_states, rhs, derived

h = lambda r: r - 1 - np.log(r)


def main(seed, control, nets=700, m=1500):
    rng = np.random.default_rng(seed)
    used = pos = posnets = cases = 0
    worst, err = -np.inf, 0.
    while used < nets:
        P = random_stages(rng, True)
        eq = equilibrium(P)
        if eq is None or min(e.min() for e in eq) < 1e-7:
            continue
        x, I, z = eq
        c, n = P["city"], len(x)
        rho = np.array([P["rho"][c == i][0] for i in range(n)])
        A, X0, _, _ = derived(P)
        C, B, v, F = couplings(P, eq)
        X, Y, Z = random_states(rng, eq, c, m)
        dX, dY, dZ = rhs(P, X, Y, Z)
        N, dN = np.array([Y[:, c == i].sum(1) for i in range(n)]).T, np.array([dY[:, c == i].sum(1) for i in range(n)]).T
        Ns = np.array([I[c == i].sum() for i in range(n)])
        slow = P["nu"] < rho                                   # case 1, else case 2
        g, d = rho + P["mu"], P["de"] + rho + P["mu"]
        top = np.where(slow, X0, A * X0 / d)                   # shifted z = top - x - N
        zz, dzz, zs = top - X - N, -dX - dN, top - x - Ns
        w = np.where(slow, C * P["de"] * Ns / (A * X0), C)
        if control:
            zz, dzz, zs = Z, dZ, z
        ok = (zz > 0).all(1)                                   # the shifted z is positive on the limit sets only
        with np.errstate(all="ignore"):
            parts = np.concatenate([C * (1 - x / X) * dX, (v / F) * (1 - I / Y) * dY, w * (1 - zs / zz) * dzz], 1)[ok]
            size = np.abs(parts).sum(1)
        V = parts.sum(1)
        if not control and ok.any():                           # formula of SATZ.md
            s, u, e = (X / x)[ok], (zz / zs)[ok], (Y / I)[ok]
            be = C[:, None] * x[:, None] * P["W"] * I
            phi = e @ (be / B[:, None]).T
            j = s * phi
            form = (v * P["b"] * (B / C)[c] / F * h(j[:, c] / e)).sum(1)
            for q in range(len(c)):
                for p in range(len(c)):
                    if P["t"][p, q]:
                        form += v[q] * P["t"][p, q] * I[p] / F[q] * h(e[:, p] / e[:, q])
            form += (B * np.log(phi) - np.log(e) @ be.T).sum(1)
            xi, X_ = (x / X0), (X / X0)[ok]
            D, mm = C * P["de"] * zs, P["mu"] + P["nu"]
            H = (1 - X_) * (h(u / s) + h(1 / u)) + X_ * h(1 / s)
            one = C * X0 * mm * (h(1 / s) + xi * h(s)) + D * H
            two = B * h(1 / s) + C * g * x * (s - 1)**2 / s + C * zs * (d * (u - s)**2 / (u * s) + g * (1 - 1 / s) * (u - 1))
            form += np.where(slow, one, two).sum(1)
            with np.errstate(all="ignore"):
                err = max(err, np.nanmax(np.abs(form + V) / (size + form)))
        r = V / size
        used += 1
        cases += int((~slow).sum())
        k = int((r > 1e-9).sum())
        pos += k
        posnets += k > 0
        worst = max(worst, r.max(initial=-np.inf))
    print(f"seed {seed}{' CONTROL' if control else ''}: {used} networks ({cases} cities with nu >= rho), V' > 0 in {pos} states "
          f"({posnets} networks), largest V'/scale {worst:.2g}" + ("" if control else f", largest relative deviation from the formula {err:.1g}"))


main(int(sys.argv[1]), len(sys.argv) > 2)
