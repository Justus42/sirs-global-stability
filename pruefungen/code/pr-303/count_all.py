"""How many interior equilibria do the three examples have? Exhaustive interval search.

Reduction (own, from Tudor's (2.4) with epsilon = 0): given T = sum N_j I_j, I_2, I_4, the
groups can be evaluated in the order 1, 2, 3, 4 and three scalar equations remain.
Outward rounding: every floating point operation is widened by one ulp on both sides.
Boxes are discarded (range test or empty Krawczyk image), certified (Krawczyk image inside)
or split. Near the disease-free state a positive left vector w with w A(S) > 0 excludes
equilibria. The run is a proof of the count if it ends with no undecided box.
"""
from fractions import Fraction as Fr
import numpy as np
from examples_strict import parameters

dn = lambda x: np.nextafter(x, -np.inf)
up = lambda x: np.nextafter(x, np.inf)


class V:
    """vector of intervals"""
    def __init__(s, a, b): s.a, s.b = a, b
    @staticmethod
    def c(q):
        q = Fr(q); f = float(q)
        return V(np.float64(f if Fr(f) <= q else dn(f)), np.float64(f if Fr(f) >= q else up(f)))
    def __add__(s, o): return V(dn(s.a + o.a), up(s.b + o.b))
    def __neg__(s): return V(-s.b, -s.a)
    def __sub__(s, o): return V(dn(s.a - o.b), up(s.b - o.a))
    def __mul__(s, o):
        p = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return V(dn(np.minimum(np.minimum(p[0], p[1]), np.minimum(p[2], p[3]))),
                 up(np.maximum(np.maximum(p[0], p[1]), np.maximum(p[2], p[3]))))
    def inv(s):
        assert np.all(s.a > 0)
        return V(dn(1 / s.b), up(1 / s.a))


class D:
    """value and gradient (three partial derivatives)"""
    def __init__(s, v, g): s.v, s.g = v, g
    def __add__(s, o): return D(s.v + o.v, [x + y for x, y in zip(s.g, o.g)])
    def __sub__(s, o): return D(s.v - o.v, [x - y for x, y in zip(s.g, o.g)])
    def __mul__(s, o): return D(s.v * o.v, [x * o.v + s.v * y for x, y in zip(s.g, o.g)])
    def inv(s):
        i = s.v.inv(); m = -(i * i)
        return D(i, [m * x for x in s.g])


def system(p, X):
    """X: list of three V. Returns f (three D)."""
    N, lam, th, ga = p["N"], p["lam"], p["theta"], p["gamma"]
    d = [p["rho"][i] + p["mu"][i] for i in range(4)]
    Z = V.c(0)
    K = lambda q: D(V.c(q), [Z, Z, Z])
    var = []
    for i in range(3):
        g = [Z, Z, Z]; g[i] = V.c(1)
        var.append(D(X[i], g))
    T, I2, I4 = var
    c = [[lam[i][j] * N[j] / N[i] for j in range(4)] for i in range(4)]
    # J_i = base_i T + rest; base_i is chosen so that the remainder uses known groups only
    b = [lam[0][0] / N[0], lam[1][0] / N[1], lam[2][0] / N[2], lam[3][1] / N[3]]
    r = [[c[i][j] - b[i] * N[j] for j in range(4)] for i in range(4)]
    assert r[0][1] == r[0][2] == 0 and r[0][0] == 0
    assert r[2][2] == 0 and r[2][0] == 0
    J1 = K(b[0]) * T + K(r[0][3]) * I4
    S1 = K(d[0] * (1 - p["phi"])) * (K(d[0] + th[0]) + J1).inv()
    I1 = J1 * S1 * K(1 / (d[0] + ga[0]))
    K2 = K(d[1] + ga[1]) * I2 - K(d[1]) * I1
    S2 = (K(d[1]) * S1 - K2) * K(1 / (d[1] + th[1]))
    ok = (K2.v.b > 0) & (S2.v.b > 0)          # u_2 > 0 and S_2 > 0 are necessary
    J3 = K(b[2]) * T + K(r[2][1]) * I2 + K(r[2][3]) * I4
    S3 = K(d[2]) * S2 * (K(d[2] + th[2]) + J3).inv()
    I3 = (J3 * S3 + K(d[2]) * I2) * K(1 / (d[2] + ga[2]))
    J2 = K(b[1]) * T + K(r[1][1]) * I2 + K(r[1][2]) * I3 + K(r[1][3]) * I4
    J4 = K(b[3]) * T + K(r[3][0]) * I1 + K(r[3][2]) * I3 + K(r[3][3]) * I4
    S4 = K(d[3]) * S3 * (K(d[3] + th[3]) + J4).inv()
    f1 = J2 * S2 - K2
    f2 = J4 * S4 + K(d[3]) * I3 - K(d[3] + ga[3]) * I4
    f3 = K(N[0]) * I1 + K(N[1]) * I2 + K(N[2]) * I3 + K(N[3]) * I4 - T
    return [f1, f2, f3], ok


def origin_box(p, h):
    """Is there no equilibrium other than the disease-free one with T<=h[0], I2<=h[1], I4<=h[2]?
    Exact: w > 0 with w^T A(S_low) > 0."""
    N, lam, th, ga = p["N"], p["lam"], p["theta"], p["gamma"]
    d = [p["rho"][i] + p["mu"][i] for i in range(4)]
    c = [[lam[i][j] * N[j] / N[i] for j in range(4)] for i in range(4)]
    S, prev = [], 1 - p["phi"]
    for i in range(4):
        J = max(lam[i]) / N[i] * h[0]          # J_i <= max_j(lam_ij)/N_i * T
        prev = d[i] * prev / (d[i] + th[i] + J)
        S.append(prev)
    A = [[c[i][j] * S[i] - ((d[i] + ga[i]) if i == j else 0) + (d[i] if j == i - 1 else 0)
          for j in range(4)] for i in range(4)]
    Af = np.array(A, dtype=float) + 0.05
    val, vec = np.linalg.eig(Af.T)
    w = np.abs(vec[:, np.argmax(val.real)].real)
    for tweak in (1, .3, .1, .03, .01, 3e-3, 1e-3):   # groups 1 and 3 infect few: smaller weight
        for t3 in (1, .3, .1, .03, .01, 3e-3, 1e-3):
            ww = [Fr(float(x)) for x in (w[0] * tweak, w[1], w[2] * t3, w[3])]
            if all(x > 0 for x in ww) and all(sum(ww[i] * A[i][j] for i in range(4)) > 0 for j in range(4)):
                return True
    return False


def run(p, name):
    N, ga = p["N"], p["gamma"]
    d = [p["rho"][i] + p["mu"][i] for i in range(4)]
    cap = [d[i] / (d[i] + ga[i]) for i in range(4)]     # d(S+I)_{i-1} = ... gives I_i <= cap_i
    hi = np.array([float(sum(N[i] * cap[i] for i in range(4))), float(cap[1]), float(cap[3])]) * (1 + 1e-9)
    h = Fr(1)
    while not origin_box(p, [h]):
        h /= 2
        assert h > Fr(1, 10**9)
    h = float(h)
    lo = np.zeros((1, 3)); hh = hi[None, :].copy()
    lo[0, 0] = h                                         # T < h is excluded by the origin test
    cert, total, rounds = [], 0, 0
    while len(lo):
        rounds += 1
        total += len(lo)
        X = [V(lo[:, i], hh[:, i]) for i in range(3)]
        m = 0.5 * (lo + hh)
        f, ok = system(p, X)
        for q in f:
            ok = ok & (q.v.a <= 0) & (q.v.b >= 0)
        lo, hh, m = lo[ok], hh[ok], m[ok]
        if not len(lo): break
        X = [V(lo[:, i], hh[:, i]) for i in range(3)]
        f, _ = system(p, X)
        fm, _ = system(p, [V(m[:, i], m[:, i]) for i in range(3)])
        full = lambda v: np.broadcast_to(v, (len(lo),))
        G = np.stack([np.stack([full(0.5 * (f[i].g[j].a + f[i].g[j].b)) for j in range(3)], -1) for i in range(3)], -2)
        det = np.linalg.det(G); G[~np.isfinite(det) | (det == 0)] = np.eye(3)
        Y = np.linalg.inv(G)
        pt = lambda x: V(x, x)
        R = [V(lo[:, j], hh[:, j]) - pt(m[:, j]) for j in range(3)]
        nl, nh = lo.copy(), hh.copy()
        inside = np.ones(len(lo), bool); empty = np.zeros(len(lo), bool)
        for i in range(3):
            s = pt(m[:, i])
            for l in range(3): s = s - pt(Y[:, i, l]) * fm[l].v
            for j in range(3):
                e = V.c(int(i == j))
                for l in range(3): e = e - pt(Y[:, i, l]) * f[l].g[j]
                s = s + e * R[j]
            inside &= (s.a > lo[:, i]) & (s.b < hh[:, i])
            nl[:, i] = np.maximum(lo[:, i], s.a); nh[:, i] = np.minimum(hh[:, i], s.b)
            empty |= nl[:, i] > nh[:, i]
        for a, b in zip(nl[inside], nh[inside]): cert.append((a, b))
        keep = ~inside & ~empty
        lo, hh = nl[keep], nh[keep]
        if not len(lo): break
        w = (hh - lo) / hi
        ax = np.argmax(w, 1); ix = np.arange(len(lo))
        mid = 0.5 * (lo[ix, ax] + hh[ix, ax])
        l2, h1 = lo.copy(), hh.copy()
        h1[ix, ax] = mid; l2[ix, ax] = mid
        lo, hh = np.r_[lo, l2], np.r_[h1, hh]
        if len(lo) > 4_000_000 or rounds > 200:
            print(name, "UNDECIDED, boxes left:", len(lo)); return
    # the same root may be certified in two overlapping boxes
    uniq = []
    for a, b in cert:
        if all(np.any(a > y) or np.any(b < x) for x, y in uniq): uniq.append((a, b))
    print(f"{name}: origin excluded for T < {h:.2e}; {total} boxes, {rounds} rounds, 0 undecided; "
          f"certified {len(cert)}, disjoint {len(uniq)}")
    for a, b in sorted(uniq, key=lambda t: t[0][1]):
        print("    T, I2, I4 in", " ".join(f"[{x:.8g}, {y:.8g}]" for x, y in zip(a, b)))


if __name__ == "__main__":
    for k in (1, 2, 3):
        run(parameters(k), f"example {k}")
    p = parameters(1); p["lam"][2][1] = Fr(0)
    run(p, "control, example 1 without lambda_32 (theorem: at most one)")
