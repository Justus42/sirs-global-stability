"""Stage model: every duration runs through equal exponential stages, so the model is an ordinary differential
equation v' = L v + F (moves from susceptible to infected), F = beta * infected. No transforms, no clock grid.
Durations: protection kx stages (mean T), interval kv stages (mean M), infectious ki stages (mean DI),
latent ke stages (mean DE, 0 = none). CV of a duration with k stages is 1/sqrt(k).
Rules:
  reset        everybody not infected is vaccinated, recovery and vaccination restart the interval (rule of model.py)
  calendar     everybody not infected is vaccinated, the own schedule runs on through an infection
  unprotected  only people who have lost protection, after a wait (kv stages, mean M) since the loss
"""
import numpy as np
from scipy.optimize import brentq


class Stages:
    def __init__(self, rule, T, kx, kv, DI=7.0, ki=1, DE=0.0, ke=1):
        self.rule, self.T, self.kx, self.kv, self.DI, self.ki = rule, T, kx, kv, DI, ki
        self.DE, self.ke = DE, ke if DE else 0
        self.track = kv if rule == "calendar" else 1      # does an infected person remember the schedule?
        self.nh = kx + kv if rule == "unprotected" else (kx + 1) * kv
        self.nl = self.ke * self.track                    # latent
        self.n = self.nh + (self.ke + ki) * self.track

    def build(self, M):
        """L (linear part), sus (susceptible states), goto (state entered on infection), inf (weights), vac (dose rates)"""
        kx, kv, nh, tr = self.kx, self.kv, self.nh, self.track
        a, b = kx / self.T, (kv / M if np.isfinite(M) else 0.0)
        L = np.zeros((self.n, self.n)); vac = np.zeros(self.n)

        def move(c, to, r):
            L[c, c] -= r; L[to, c] += r
        if self.rule == "unprotected":
            for i in range(kx):
                move(i, i + 1, a)
            for j in range(kv):
                c = kx + j
                if j < kv - 1: move(c, c + 1, b)
                else: move(c, 0, b); vac[c] = b
            sus = np.arange(kx, kx + kv)
        else:
            ix = lambda i, j: i * kv + j
            for i in range(kx + 1):
                for j in range(kv):
                    c = ix(i, j)
                    if i < kx: move(c, ix(i + 1, j), a)
                    if j < kv - 1: move(c, ix(i, j + 1), b)
                    else: move(c, ix(0, 0), b); vac[c] = b
            sus = np.arange(kx * kv, (kx + 1) * kv)
        nst = self.ke + self.ki
        for m in range(nst):
            r = self.ke / self.DE if m < self.ke else self.ki / self.DI
            for j in range(tr):
                c = nh + m * tr + j
                move(c, nh + (m + 1) * tr + j if m < nst - 1 else j, r)    # recovery: clock 0, or own schedule j
                if tr > 1:
                    move(c, nh + m * tr + (j + 1) % tr, b)                 # the date passes, no dose while infected
        goto = nh + (np.arange(kv) if tr > 1 else np.zeros(len(sus), int))
        inf = np.zeros(self.n); inf[nh + self.ke * tr:] = 1
        return L, sus, goto, inf, vac

    def full(self, parts, F):
        L, sus, goto, inf, vac = parts
        A = L.copy()
        A[sus, sus] -= F
        np.add.at(A, (goto, sus), F)
        return A

    def state(self, parts, F):
        A = self.full(parts, F); A[0, :] = 1
        r = np.zeros(self.n); r[0] = 1
        return np.linalg.solve(A, r)

    def equilibrium(self, R0, M):
        beta = R0 / self.DI
        p = self.build(M)
        f = lambda lF: beta * (p[3] @ self.state(p, np.exp(lF))) / np.exp(lF) - 1
        if f(np.log(1e-9)) <= 0:
            return None
        F = np.exp(brentq(f, np.log(1e-9), np.log(beta), xtol=1e-11, rtol=1e-12))
        v = self.state(p, F)
        return dict(F=F, v=v, y=p[3] @ v, doses=p[4] @ v, parts=p, beta=beta, M=M)

    def for_doses(self, R0, D):
        def f(lM):
            e = self.equilibrium(R0, np.exp(lM))
            if e is None:                                  # no infection: doses from the infection-free state
                p = self.build(np.exp(lM)); return p[4] @ self.state(p, 1e-12) - D
            return e["doses"] - D
        lo, hi = np.log(0.5 / D), np.log(1.0 / D)
        while f(lo) < 0:
            lo -= 0.7
            if lo < np.log(1e-3 / D): return None
        while f(hi) > 0:
            hi += 0.5
            if hi > np.log(40 / D): return None
        return self.equilibrium(R0, np.exp(brentq(f, lo, hi, xtol=1e-7)))

    def eigen(self, e):
        L, sus, goto, inf, vac = e["parts"]
        J = self.full(e["parts"], e["F"])
        flow = e["beta"] * e["v"][sus]
        for c, g, w in zip(sus, goto, flow):
            J[c] -= w * inf; J[g] += w * inf
        ev = np.linalg.eigvals(J)
        return np.delete(ev, np.argmin(abs(ev)))           # the zero from "number of people is constant"

    def rhs(self, e):
        L, sus, goto, inf, vac = e["parts"]
        beta = e["beta"]; cal = self.track > 1

        def f(t, v):
            F = beta * (inf @ v); d = L @ v
            w = F * v[sus]; d[sus] -= w
            if cal: d[goto] += w
            else: d[goto[0]] += w.sum()
            return d
        return f
