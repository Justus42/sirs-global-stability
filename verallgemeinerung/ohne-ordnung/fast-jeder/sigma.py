"""Floquet exponents of waves without the big monodromy matrix (cost does not depend on n).
Perturbation of pair j: exp(sigma t) psi(t - j/n), psi of period 1. Then E J(sigma) psi = psi, where J(sigma) is the
linearised pair with d/dt replaced by d/dt + sigma, and E is the evaluation at t + 1/n. Multiplier = exp(sigma).
The imaginary part counts: |Im sigma| runs up to pi n (mode of the ring), it is not taken modulo 2 pi."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ring  # noqa: E402,F401
import wave as wv  # noqa: E402


class Limit:
    """operators of the limit pair around the wave l"""
    def __init__(s, G, l, m, c, n):
        lv, lo, *_ = wv.limit_pair(G, l, m, c)
        s.G, s.E = G, G.ev(G.t+1/n)
        s.a, s.b = m*np.exp(-lv), m*np.exp(-l)
        s.c, s.d = c*np.exp(lv-lo), c*np.exp(lv)

    def T(s, z):
        """E J(z) - I and its derivative by z"""
        N, I = s.G.N, np.eye(s.G.N)
        A = np.linalg.inv(s.G.D+z*I+np.diag(s.a))
        B = np.linalg.inv(s.G.D+z*I+np.diag(s.c))
        J1 = A*s.b
        d1 = -A@J1
        J2 = B*s.d
        d2 = -B@J2
        return s.E@(J1-J2@J1)-I, s.E@(d1-d2@J1-J2@d1)


def refine(op, z, it=12, psi=None):
    """Newton for (sigma, psi); start: singular vector of T(z)"""
    if psi is None:
        T, _ = op.T(z)
        lu = np.linalg.inv(T)
        rng = np.random.default_rng(0)
        psi = rng.normal(size=len(T))+0j
        for _ in range(4):
            psi = lu@psi
            psi /= np.linalg.norm(psi)
    a = psi.conj()/np.vdot(psi, psi)
    for _ in range(it):
        T, d = op.T(z)
        r = np.r_[T@psi, a@psi-1]
        s = np.linalg.solve(np.block([[T, (d@psi)[:, None]], [a[None], np.zeros((1, 1))]]), -r)
        psi, z = psi+s[:-1], z+s[-1]
        if abs(s[-1]) < 1e-11:
            return z, psi, True
    return z, psi, False


def count(op, x0=1e-3, x1=3., y=40., step=.05):
    """number of exponents with x0 < Re < x1, |Im| < y (argument principle, adaptive)"""
    def f(z):
        s, _ = np.linalg.slogdet(op.T(z)[0])
        return s
    P = [x0-1j*y, x1-1j*y, x1+1j*y, x0+1j*y, x0-1j*y]
    tot = 0.
    for p, q in zip(P, P[1:]):
        k = max(2, int(abs(q-p)/step/8))
        t = list(np.linspace(0, 1, k+1))
        v = [f(p+(q-p)*u) for u in t]
        i = 0
        while i < len(t)-1:
            w = np.angle(v[i+1]/v[i])
            if abs(w) > .7 and t[i+1]-t[i] > 1e-5:
                u = (t[i]+t[i+1])/2
                t.insert(i+1, u)
                v.insert(i+1, f(p+(q-p)*u))
            else:
                tot += w
                i += 1
    return tot/2/np.pi
