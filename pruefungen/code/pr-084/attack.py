"""Reviewer's attack on PR 84: V' of the whole function V, from the four original equations with births.

Floating point only finds candidates.  Every rate set has rational rates, x*, a*, y*, eps, p and a rational matrix P whose matrix
inequality (4) is checked exactly, and the sign of V' at the worst states found is decided in fractions.
R0 lies just above the limit 1 + T/(T + G) or far above it, the rates often on the boundary of (L).
At R0 exactly on the limit the function of `vermutung-15-schwelle` is checked too (q = 1 part, N < Q), so that the two ranges meet.
Usage: python3 attack.py SEED SECONDS          Needs numpy.
"""
import sys
import time
from fractions import Fraction as Fr

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))
fr = lambda v, d=10**6: Fr(float(v)).limit_denominator(d)


def rates(wrong):
    """(alpha, kappa, gamma, delta, nu, mu) satisfying the hypotheses exactly; wrong: delta = 4 Gamma instead of <= Gamma/6"""
    while True:
        wid = rng.choice([.5, 2, 4])
        al, ka, ga = [fr(np.exp(v), 1000) + Fr(1, 1000) for v in rng.uniform(-wid, wid, 3)]
        u = rng.random()
        if u < .15:
            ka = Fr(0)
        elif u < .25:
            ka = ga
        elif u < .4:
            ka = ga * (1 + fr(rng.uniform(-.05, .05), 1000))
        mu = Fr(0) if rng.random() < .5 else min(al, ga) * fr(np.exp(rng.uniform(-6, 0)), 1000)
        if mu > 0 and rng.random() < .1:
            ga = Fr(0)
        r, g = al + ka + mu, ga + mu
        Gam = g * r / (al + g)
        de = Gam * (Fr(1, 6) if rng.random() < .5 else fr(np.exp(-rng.exponential(2)), 10**4) / 6)
        if wrong:
            de = 4 * Gam
        top = min(Gam, 4 * g - de)
        if de <= 0 or top < mu:
            continue
        nu = (top - mu) * rng.choice([Fr(0), Fr(1), fr(rng.random(), 1000), fr(rng.random()**4, 1000)])
        assert wrong or (6 * de <= Gam and nu + mu <= Gam and de + nu + mu <= 4 * g)
        return al, ka, ga, de, nu, mu


def neg_semidef(M):
    """exact test that the symmetric 3x3 matrix M is negative semidefinite (all principal minors of -M are >= 0)"""
    A = [[-v for v in row] for row in M]
    two = lambda i, j: A[i][i] * A[j][j] - A[i][j]**2
    det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2]**2) - A[0][1] * (A[0][1] * A[2][2] - A[1][2] * A[0][2])
           + A[0][2] * (A[0][1] * A[1][2] - A[1][1] * A[0][2]))
    return all(A[i][i] >= 0 for i in range(3)) and two(0, 1) >= 0 and two(0, 2) >= 0 and two(1, 2) >= 0 and det >= 0


def form(al, ka, ga, de, nu, p):
    """rational P = (P11, P12, P22), S1 = P11 z^2 + 2 P12 z y + P22 y^2, satisfying (4) exactly (Gamma = 1), or None"""
    m = al + ga
    M = [[-(ka + de), ga - ka], [-al, -m]]
    G = [nu - ka, -al]
    if ka > ga:
        c2 = (ka - ga) / ((ka - nu) * (m + nu + de) - al * (ka - ga))
        P = ((1 + al * c2) / (ka - nu) / 2, -c2 / 2, (ka - nu) * c2 / al / 2)
        tries = [P]
    else:
        tries = []
        Mf, Gf, pf = np.array(M, float), np.array(G, float)[:, None], float(p)
        e = np.array([[1.], [0.]])
        for eta in (1e-2, 1e-3, 1e-4, 1e-5):
            # P M + M'P + Q + (P G + e/2)(P G + e/2)'/p = 0 with Q = e e' + eta I, by the Hamiltonian matrix
            H11, H12 = Mf + Gf @ e.T / (2 * pf), Gf @ Gf.T / pf
            Q = e @ e.T * (1 + 1 / (4 * pf)) + eta * np.eye(2)
            w, U = np.linalg.eig(np.block([[H11, H12], [-Q, -H11.T]]))
            if (np.abs(w.real) < 1e-12).any():
                continue
            U = U[:, np.argsort(w.real)[:2]]
            X = np.real(U[2:] @ np.linalg.inv(U[:2]))
            tries.append(tuple(fr(v, 10**12) for v in (X[0, 0], (X[0, 1] + X[1, 0]) / 2, X[1, 1])))
    for a, b, c in tries:
        # quadratic form of S1' - p x^2 + z^2 + x z in (z, y, x)
        zz = 2 * (a * M[0][0] + b * M[1][0]) + 1
        yy = 2 * (b * M[0][1] + c * M[1][1])
        zy = a * M[0][1] + b * M[1][1] + b * M[0][0] + c * M[1][0]
        zx, yx = a * G[0] + b * G[1] + Fr(1, 2), b * G[0] + c * G[1]
        if neg_semidef([[zz, zy, zx], [zy, yy, yx], [zx, yx, -p]]):
            return a, b, c
    return None


def build(rt, exc, half=False):
    """everything exact; R0 = (limit)*(1 + exc) above 1"""
    al, ka, ga, de, nu, mu = rt
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    Gam = g * r / (al + g)
    T, G = (r + de + de * al / g) / A, 1 + (al + ka - nu) / g
    assert G > 0 and T > 0
    R0 = 1 + T / (T + G) * (1 + exc)
    xs = (mu + de) / A / R0
    as_ = ((mu + de) / A - xs) / T
    ys = al * as_ / g
    lam = de / (de + mu)
    a1, k1, g1, n1, d1 = al / Gam, (ka + mu) / Gam, g / Gam, (nu + mu) / Gam, de / Gam
    m = a1 + g1
    ell = xs / (as_ + ys)
    n, t = n1 * ell, d1 * ell
    if k1 > g1:
        p = Fr(0)
    else:
        p0 = max(1 - k1 + (n1 - k1) * (n1 + d1) / m, Fr(0)) * m / (m + k1 + d1)**2
        pm = min(Fr(1, 3), 1 / (3 * t), 4 / (9 * t * t))
        if p0 >= pm:
            return 'p0 too large'
        p = p0 + (pm - p0) * rng.choice([Fr(1, 20), Fr(1, 2), Fr(1)])
    P = form(a1, k1, g1, d1, n1, p)
    if P is None:
        return None
    K = 1 + n
    eps = t * (1 + K) / (K * K + K * t - p * t * t) * (Fr(1, 2) if half else 1)
    return dict(rt=rt, Gam=Gam, xs=xs, as_=as_, ys=ys, r=r, Ns=lam * (as_ + ys), lam=lam, al1=a1, P=P, wt=d1 * eps / ell, R0=R0)


def vdot(st, q, x, a, y, parts=False):
    """V' per unit of scaled time; works for fractions and for arrays"""
    al, ka, ga, de, nu, mu = st['rt']
    xs, as_, ys = st['xs'], st['as_'], st['ys']
    J = st['r'] * as_ * (x / xs) * ((1 - q) * (a / as_) + q * (y / ys))
    f = st['lam'] / (st['Ns'] * st['Gam'])
    dx = f * (mu - J - (mu + nu) * x + de * (1 - x - a - y))
    da = f * (J - (al + ka + mu) * a)
    dy = f * (al * a - (ga + mu) * y)
    e = st['lam'] / st['Ns']
    yh, zh, dz = e * (y - ys), -e * (x - xs + a - as_ + y - ys), -(dx + da + dy)
    a0 = e * as_
    P1, P2, P3 = st['P']
    c = [(1 - xs / x) * dx, (1 - as_ / a) * da, (q / (st['al1'] * a0) * (1 - ys / y) * dy) if q else 0 * x,
         st['wt'] * 2 * (P1 * zh + P2 * yh) * dz, st['wt'] * 2 * (P2 * zh + P3 * yh) * dy]
    return c if parts else sum(c)


def as_float(st):
    g = lambda v: tuple(map(float, v)) if isinstance(v, tuple) else float(v)
    return {k: g(v) for k, v in st.items()}


def search(st, q, n=1500, steps=25):
    """largest relative V' found, with local maximisation; returns the sign decided in fractions if it looks nonnegative"""
    sf, qf = as_float(st), float(q)
    E = np.array([sf['xs'], sf['as_'], sf['ys']])

    def f(S):
        c = np.array(vdot(sf, qf, *S.T, parts=True))
        return c.sum(0) / (np.abs(c).sum(0) + 1e-300)
    ok = lambda S: (S.min(1) > 0) & (S.sum(1) <= 1) & (np.abs(S / E - 1).max(1) > 1e-3)
    B = np.exp(rng.uniform(np.log(1e-9), 0, (n, 4)))
    S = np.vstack([E * np.exp(rng.normal(size=(n, 3)) * rng.choice([.01, .1, .5, 2], size=(n, 1))), (B / B.sum(1)[:, None])[:, :3], B[:, :3],
                   E * np.exp(np.outer(rng.normal(size=n), [1, 0, 0]) * .7 + rng.normal(size=(n, 3)) * .02)])
    S = S[ok(S)]
    b = S[np.argsort(-f(S))[:60]]
    for _ in range(steps):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.001, .01, .1, .5], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((f(c) > f(b))[:, None], c, b)
    v = f(b)
    i = v.argmax()
    if v[i] < -1e-7:
        return v[i], False
    X = [Fr(float(w)) for w in b[i]]
    return v[i], vdot(st, q, *X) >= 0


def lower_theorem(rt, n=4000):
    """q = 1 part of vermutung-15-schwelle exactly at R0 = limit: N < Q (floating point), after an exact test of its hypotheses"""
    al, ka, ga, de, nu, mu = rt
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    T, G = (r + de + de * al / g) / A, 1 + (al + ka - nu) / g
    assert al > 0 and de > 0 and g > 0 and nu < al + ka + ga + mu and T / (T + G) == 1 / ((T + G) / T)
    T, G = float(T), float(G)
    tau = T + G                                          # R0 on the limit
    sg = np.concatenate([rng.uniform(-1, 1, n), -1 + 10**rng.uniform(-9, 0, n), 10**rng.uniform(-6, 2, n)])
    e, w = 10**rng.uniform(-6, 2, 3 * n), 10**rng.uniform(-6, 3, 3 * n) - 1
    N = -sg * w - w * w / (1 + w)
    Q = ((tau * sg - e * w)**2 + T * G * (e * (1 + w) - 1)**2) / (tau * (T + G))
    return (N >= Q).any()


if __name__ == '__main__':
    end = time.time() + float(sys.argv[2])
    cnt = dict(sets=0, above=0, noform=0, p0=0, viol=0, low=0, ctl=0, ctlv=0, half=0, halfv=0)
    worst = -1.
    while time.time() < end:
        rt = rates(False)
        exc = Fr(1, 10**6) if rng.random() < .4 else fr(np.exp(rng.normal() * 3), 10**4) + Fr(1, 10**4)
        st = build(rt, exc)
        cnt['sets'] += 1
        cnt['above'] += rt[1] > rt[2]
        cnt['low'] += bool(lower_theorem(rt))
        if st == 'p0 too large':
            cnt['p0'] += 1
        elif st is None:
            cnt['noform'] += 1
        else:
            for q in (Fr(0), Fr(1), fr(rng.random(), 1000)):
                v, bad = search(st, q)
                cnt['viol'] += bool(bad)
                worst = max(worst, v)
            st = build(rt, exc, half=True)
            if isinstance(st, dict):
                cnt['half'] += 1
                cnt['halfv'] += bool(search(st, Fr(1))[1])
        st = build(rates(True), Fr(1, 1000))
        if isinstance(st, dict):
            cnt['ctl'] += 1
            cnt['ctlv'] += bool(search(st, Fr(1))[1])
    print(f"theorem: {cnt['sets']} rate sets ({cnt['above']} with kappa > gamma), q = 0, 1 and random: V' >= 0 (exact sign) in {cnt['viol']}, largest relative V' {worst:.1e}")
    print(f"   p0 not below the allowed p: {cnt['p0']}, no rational P found with exact (4): {cnt['noform']}")
    print(f"   older theorem at R0 = limit, same rates: N >= Q in {cnt['low']}")
    print(f"control, delta = 4 Gamma: V' >= 0 (exact sign) in {cnt['ctlv']} of {cnt['ctl']}")
    print(f"control, weight eps/2:    V' >= 0 (exact sign) in {cnt['halfv']} of {cnt['half']}")
