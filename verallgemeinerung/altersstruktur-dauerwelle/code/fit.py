"""Chooses the coordinates (u, w) for region.cpp in floating point. Nothing here is trusted:
the numbers are frozen in tubeN.json and only define which set the rigorous program checks.
Usage: python3 fit.py EXAMPLE
"""
import json
import sys

import numpy as np

import flow

E = np.array([1, 1, 1, 0, 0, 0.0])
IDX = (0, 1, 3, 4)


def return_map(M):
    a, b, c, k, g, e = (np.array([float(x) for x in v])[:, None] for v in M.q[:6])
    m = np.array([[float(x) for x in r] for r in M.q[6]])

    def F(z):
        I = np.exp(z[3:])
        mix = m @ I
        return np.concatenate([a + b * np.roll(z[:3], 1, 0) - (c + mix) * z[:3],
                               (k * mix * z[:3] + g * np.roll(I, 1, 0)) / I - e])

    def P(z, h=1e-3):
        out, act, t = np.full(z.shape, np.nan), np.ones(z.shape[1], bool), 0.0
        while act.any():
            k1 = F(z); k2 = F(z + h / 2 * k1); k3 = F(z + h / 2 * k2); k4 = F(z + h * k3)
            y = z + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            q = act & (z[5] < 0) & (y[5] >= 0) & (t > 0.02)
            if q.any():
                s = y[:, q]
                for _ in range(4):
                    f = F(s)
                    d = -s[5] / f[5]
                    s = s + d * F(s + d / 2 * f)
                out[:, q] = s
                act &= ~q
            z, t = y, t + h
        return out
    return P


def main():
    ex = int(sys.argv[1])
    P = return_map(flow.example1() if ex == 1 else flow.example2())
    z = np.array([1.4, 1.55, 1.5, -.02, .03, 0])[:, None]
    for _ in range(300):
        z = P(z, 2e-3)
    for _ in range(3):
        z = P(z)
    p, d, H = z[:, 0], 1e-5, np.eye(6)[:, :5]
    DP = ((P(z + d * H) - P(z - d * H)) / (2 * d))[:5]
    ev, L = np.linalg.eig(DP.T)
    l = L[:, np.argmax(abs(ev))].real
    l /= l @ (p - E)[:5]
    s = np.concatenate([np.linspace(.08, .9, 16), np.linspace(1.1, 3.4, 16)])
    Y, Z = E[:, None] + (p - E)[:, None] * s, []
    for i in range(6):
        Y = P(Y)
        if i > 1:
            Z.append(Y)
    Z = np.concatenate(Z, 1)
    u = l @ (Z - E[:, None])[:5]
    c = [np.polyfit(u, Z[i], 7) for i in IDX]
    print("example", ex, "point", p, "leading multiplier", max(abs(ev)), "l", l, "u range", u.min(), u.max(),
          "fit error", [float(f"{abs(np.polyval(q, u) - Z[i]).max():.1e}") for q, i in zip(c, IDX)])
    num = lambda v: [float(f"{x:.9g}") for x in v]
    json.dump(dict(l=num(l), c=[num(q[::-1]) for q in c]), open(f"tube{ex}.json", "w"), indent=1)


main()
