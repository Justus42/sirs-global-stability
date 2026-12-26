"""Stages 1 and 2: a periodic solution near a numerical one, and its Floquet multipliers.

Unknowns z = (y_1..y_5, T) with y_6 = 1 fixed (I_3 at its equilibrium value).
G(z) = phi_T(y) - y. Krawczyk's test on a box Z around an approximate zero proves that Z
contains exactly one zero of G. High precision makes plain interval steps accurate enough.
Usage: python3 orbit.py 1   or   python3 orbit.py 2
"""
import json
import os
import sys
import time

from flint import arb, arb_mat, ctx

import flow
from flow import ball, inside, sym

PREC, K, STEPS = 320, 44, 400


def mid(v):
    return arb(v.mid())


def simulate(M, t_end):
    """Plain floats, RK4: approximate point on the attracting cycle and its period."""
    a, b, c, k, g, e = ([float(x) for x in v] for v in M.q[:6])
    m = [[float(x) for x in r] for r in M.q[6]]

    def f(y):
        r = [0.0] * 6
        for i in range(3):
            mix = m[i][0] * y[3] + m[i][1] * y[4] + m[i][2] * y[5]
            r[i] = a[i] - (c[i] + mix) * y[i] + (b[i] * y[i - 1] if i else 0)
            r[3 + i] = k[i] * mix * y[i] - e[i] * y[3 + i] + (g[i] * y[2 + i] if i else 0)
        return r
    y, h, t, last = [1.4, 1.56, 1.52, 0.98, 1.03, 1.0], 1e-3, 0.0, None

    def rk(y, h):
        k1 = f(y)
        k2 = f([p + h / 2 * q for p, q in zip(y, k1)])
        k3 = f([p + h / 2 * q for p, q in zip(y, k2)])
        k4 = f([p + h * q for p, q in zip(y, k3)])
        return [p + h / 6 * (q1 + 2 * q2 + 2 * q3 + q4) for p, q1, q2, q3, q4 in zip(y, k1, k2, k3, k4)]
    while t < t_end:
        z = rk(y, h)
        if y[5] < 1 <= z[5]:
            lo, hi = 0.0, h
            for _ in range(50):
                md = (lo + hi) / 2
                lo, hi = (md, hi) if rk(y, md)[5] < 1 else (lo, md)
            now = t + lo
            res = rk(y, lo), (now - last if last else None)
            last = now
        y, t = z, t + h
    return res


def period_map(M, y, T, variational=True):
    """phi_T(y), Dphi_T over the box y, hull of the solution, for the ball T."""
    h = arb(T.mid()) / STEPS
    h = arb(h.mid())
    V = arb_mat([[int(i == j) for j in range(6)] for i in range(6)])
    tube, low, high = None, None, None                     # low/high: values y_6 really takes
    for s in range(STEPS):
        hs = h if s < STEPS - 1 else T - h * (STEPS - 1)
        z, B = M.flow(y, hs, K)
        if variational:
            V = M.dflow(y, hs, K, B) * V
        tube = B if tube is None else [p.union(q) for p, q in zip(tube, B)]
        y = z
        low = y[5].upper() if low is None else low.min(y[5].upper())
        high = y[5].lower() if high is None else high.max(y[5].lower())
    return y, V, tube, (low, high)


def dG(M, y1, V):
    f = M.rhs(y1)
    return arb_mat([[V[i, j] - int(i == j) for j in range(5)] + [f[i]] for i in range(6)])


def main():
    ctx.prec = PREC
    ex = int(sys.argv[1])
    M = flow.example1() if ex == 1 else flow.example2()
    M.set_prec()
    t0 = time.time()
    y, T = simulate(M, 25.0)
    z = [arb(v) for v in y[:5]] + [arb(T)]
    for it in range(12):                                  # Newton, midpoints only
        y1, V, _, _ = period_map(M, z[:5] + [arb(1)], z[5], variational=it < 2)
        G = [a - b for a, b in zip(y1, z[:5] + [arb(1)])]
        size = max(float(abs(mid(g))) for g in G)
        print(f"  Newton {it}: defect {size:.1e}", flush=True)
        if size < 1e-45:
            break
        if it < 2:                                        # later steps reuse the slope
            J = dG(M, y1, V)
            J = arb_mat([[mid(J[i, j]) for j in range(6)] for i in range(6)])
        d = J.solve(arb_mat([[mid(g)] for g in G]))
        z = [mid(a - d[i, 0]) for i, a in enumerate(z)]
    Y = arb_mat([[mid(v) for v in r] for r in J.inv().tolist()])
    rad = arb(10) ** -33
    Z = [v + sym(rad) for v in z]
    y1, _, _, _ = period_map(M, z[:5] + [arb(1)], z[5], variational=False)
    G = arb_mat([[a - b] for a, b in zip(y1, z[:5] + [arb(1)])])
    yb, V, tube, ext = period_map(M, Z[:5] + [arb(1)], Z[5])
    J = dG(M, yb, V)
    E = arb_mat([[int(i == j) for j in range(6)] for i in range(6)]) - Y * J
    Kr = arb_mat([[v] for v in z]) - Y * G + E * arb_mat([[sym(rad)]] * 6)
    ok = all(inside(Kr[i, 0], Z[i]) for i in range(6))
    print("  sizes: Y*G", max(float(abs((Y * G)[i, 0]).upper()) for i in range(6)), " I - Y*DG", max(float(abs(E[i, j]).upper()) for i in range(6) for j in range(6)), " G", max(float(abs(G[i, 0]).upper()) for i in range(6)))
    print(f"Example {ex}. Krawczyk test on a box of radius 1e-33: {'PASSED' if ok else 'FAILED'}")
    assert ok
    Z = [Kr[i, 0] for i in range(6)]
    print("  period T =", Z[5].str(30))
    print("  point / equilibrium =", [v.str(20) for v in Z[:5]], "1")
    names = ["S_1", "S_2", "S_3", "I_1", "I_2", "I_3"]
    for i in range(6):
        w = tube[i] * ball(M.eq[i])
        print(f"  {names[i]} stays in [{float(w.lower()):.7f}, {float(w.upper()):.7f}], equilibrium {float(M.eq[i]):.7f}")
        assert w.lower() > 0
    print(f"  I_3 really gets below {float((ext[0] * ball(M.eq[5])).upper()):.7f} and above {float((ext[1] * ball(M.eq[5])).lower()):.7f}")
    f = M.rhs(Z[:5] + [arb(1)])
    assert f[5] > 0
    print("  I_3' at the start / I_3* =", f[5].str(12), "> 0, so the solution is not constant")
    # derivative of the return map to {y_6 = 1}
    P = arb_mat([[V[i, j] - f[i] / f[5] * V[5, j] for j in range(5)] for i in range(5)])
    X, n = P, 1
    while n < 256:
        X, n = X * X, 2 * n
    nrm = max((sum((abs(X[i, j]) for j in range(5)), arb(0)).upper() for i in range(5)), key=float)
    print(f"  max-norm of DP^{n} <= {float(nrm):.3e}  {'< 1: STABLE' if nrm < 1 else 'no statement'}")
    assert nrm < 1
    print(f"  so every multiplier of the return map has modulus <= {float(nrm) ** (1 / n) * (1 + 1e-9):.6f}")
    # leading multiplier, not needed for the proof: guess by power iteration, then det(DP - x)
    # must change its sign between guess - 5e-11 and guess + 5e-11
    v = [arb(1)] * 5
    for _ in range(2000):
        v = [mid(sum(P[i, j] * v[j] for j in range(5))) for i in range(5)]
        r, v = v[0], [mid(x / v[0]) for x in v]
    d = [(P - arb_mat([[(r + s) * int(i == j) for j in range(5)] for i in range(5)])).det() for s in (-arb("5e-11"), arb("5e-11"))]
    assert d[0] * d[1] < 0
    print(f"  leading multiplier (not needed for the proof): {float(r):.10f}, error below 1e-10")
    # the same cycle as in region.cpp: its point lies in the zone where the return map contracts
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"tube{ex}.json")) as fh:
        tb = json.load(fh)
    zl = Z[:3] + [Z[3].log(), Z[4].log()]
    u = sum(arb(l) * (v - e) for l, v, e in zip(tb["l"], zl, (1, 1, 1, 0, 0)))
    ws = []
    for q, i in zip(tb["c"], (0, 1, 3, 4)):
        p = arb(0)
        for a in reversed(q):
            p = p * u + arb(a)
        ws.append(zl[i] - p)
    assert abs(u - 1) < arb("0.0009") and all(abs(w) < arb("0.000009") for w in ws)
    print("  coordinates of region.cpp: u =", u.str(12), " max |w_i| <=", f"{max(float(abs(w).upper()) for w in ws):.1e}",
          "(inside the contraction zone)")
    print(f"  time {time.time() - t0:.0f} s, precision {ctx.prec} bits, {STEPS} steps, order {K}")


if __name__ == "__main__":
    main()
