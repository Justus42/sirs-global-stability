"""Stability of the endemic steady state with a full (non-separable) contact matrix (floating point).

People are followed by exact age a in [0, n).  x(a) = distribution of a cohort over the immune states
(sums to 1, conditional on being alive), with
    x' = (A0 + lam(a) A1) x,   x(0) = x0,
and lam constant on each one-year age class j:
    lam_j = q * sus_j * sum_k C_jk * P_k,   P_k = mean over class k of  kappa . x.
C_jk = contacts per year of one person of class j with people of class k, as measured.
Ageing is exact (cohorts move along characteristics); there is no numerical diffusion in age.

A small perturbation e^{zt} of lam gives a perturbation P = G(z) dlam; z is an eigenvalue iff
det(I - q diag(sus) C G(z)) = 0.
"""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")      # many small matrices: threads only slow things down
import numpy as np


def models(kind, g, w, e=None, nu=None, **k):
    """Return A0, A1, kappa, x0. Rates per year: g recovery, w loss of immunity, e end of latency."""
    if kind == "SIRS":
        A0 = [[0, 0, w], [0, -g, 0], [0, g, -w]]
        A1 = [[-1, 0, 0], [1, 0, 0], [0, 0, 0]]
        kap, x0 = [0, 1, 0], [1, 0, 0]
    elif kind == "SEIRS":
        A0 = [[0, 0, 0, w], [0, -e, 0, 0], [0, e, -g, 0], [0, 0, g, -w]]
        A1 = [[-1, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
        kap, x0 = [0, 0, 1, 0], [1, 0, 0, 0]
    elif kind == "SIRWS":
        # full immunity R -> waning W -> S, W is boosted back to R at rate nu*lam; mean immunity 1/w
        A0 = [[0, 0, 0, 2 * w], [0, -g, 0, 0], [0, g, -2 * w, 0], [0, 0, 2 * w, -2 * w]]
        A1 = [[-1, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, nu], [0, 0, 0, -nu]]
        kap, x0 = [0, 1, 0, 0], [1, 0, 0, 0]
    elif kind == "STAGES":
        # latency (if e), k["ni"] infectious stages, k["nr"] stages of immunity, Erlang distributed durations
        ne, ni, nr = int(e is not None), k["ni"], k["nr"]
        n = 1 + ne + ni + nr
        rate = [0] + [e] * ne + [g * ni] * ni + [w * nr] * nr
        A0, A1 = np.zeros((n, n)), np.zeros((n, n))
        A1[0, 0], A1[1, 0] = -1, 1
        for i in range(1, n):                          # rates a little apart: distinct eigenvalues
            r = rate[i] * (1 + 1e-3 * i)
            A0[i, i] -= r
            A0[(i + 1) % n, i] += r
        kap, x0 = [0] * (1 + ne) + [1] * ni + [0] * nr, [1] + [0] * (n - 1)
    elif kind == "TWO":
        # Wearing and Rohani 2009 without vaccination: S1, E1, I1, R, S2, E2, I2; repeat infections eta-infectious
        A0, A1 = np.zeros((7, 7)), np.zeros((7, 7))
        for (A, i, j, r) in ((A1, 0, 1, 1), (A0, 1, 2, e), (A0, 2, 3, g), (A0, 3, 4, w), (A1, 4, 5, 1),
                             (A0, 5, 6, e * 1.001), (A0, 6, 3, g * 1.001)):
            A[i, i] -= r
            A[j, i] += r
        kap, x0 = [0, 0, 1, 0, 0, 0, k["eta"]], [1] + [0] * 6
    elif kind == "RSV":
        # Pitzer et al. 2015: M, S1, I1, S2, I2, S3, I3, S4, I4; lifelong partial immunity
        m, (g1, g2, g3), (s1, s2, s3), (r2, r3) = k["m"], k["gs"], k["ss"], k["rho"]
        A0, A1 = np.zeros((9, 9)), np.zeros((9, 9))

        def flow(A, i, j, r):
            A[i, i] -= r
            A[j, i] += r
        flow(A0, 0, 1, m)
        for (i, j, r) in ((2, 3, g1), (4, 5, g2), (6, 7, g3), (8, 7, g3 * 1.001)):
            flow(A0, i, j, r)
        for (i, j, r) in ((1, 2, 1), (3, 4, s1), (5, 6, s2), (7, 8, s3)):
            flow(A1, i, j, r)
        kap, x0 = [0, 0, 1, 0, r2, 0, r3, 0, r3], [1] + [0] * 8
    return tuple(np.array(v, float) for v in (A0, A1, kap, x0))


def _phi(x):
    """(e^x - 1)/x"""
    x = np.asarray(x, complex)
    small = np.abs(x) < 1e-5
    y = np.where(small, 1, x)
    return np.where(small, 1 + x / 2 + x * x / 6, np.expm1(y) / y)


class Steady:
    """Cohort solution for given lam (per class); class length h years."""

    def __init__(self, model, lam, h=1.0):
        A0, A1, kap, x0 = model
        self.A1, self.kap, self.h = A1, kap, h
        A = A0[None] + np.asarray(lam, float)[:, None, None] * A1[None]
        self.d, self.V = np.linalg.eig(A.astype(complex))
        self.Vi = np.linalg.inv(self.V)
        self.cond = np.linalg.cond(self.V).max()
        # total mass is conserved: perturbations have no component in the mode d = 0. Drop it exactly,
        # otherwise rounding errors in it are amplified by e^{-z a} for Re z < 0.
        self.live = (np.abs(self.d) > 1e-7).astype(float)
        n = len(lam)
        self.c = np.empty((n, len(x0)), complex)       # x(a) = V (c * e^{d (a - a_k)})
        x = x0.astype(complex)
        self.P = np.empty(n)
        for k in range(n):
            self.c[k] = self.Vi[k] @ x
            self.P[k] = ((kap @ self.V[k]) * _phi(self.d[k] * h) @ self.c[k]).real
            x = self.V[k] @ (np.exp(self.d[k] * h) * self.c[k])
        self.kV = np.einsum("s,ksm->km", kap, self.V)
        self.B = np.einsum("kms,st,ktl->kml", self.Vi, A1, self.V) * self.c[:, None, :]

    def G(self, z):
        """Response matrix for an array of z, shape (nz, n, n)."""
        z = np.atleast_1d(np.asarray(z, complex))
        z = np.where(np.abs(z) < 1e-7, 1e-7, z)
        h, d = self.h, self.d
        n, S = d.shape
        out = np.zeros((len(z), n, n), complex)
        M = d[None] - z[:, None, None]                      # nz, n, S
        E = np.exp(M * h) * self.live
        L = _phi(M * h) * self.live
        # end value of mode m driven by e^{d_l t}: e^{d_l h} h phi((M_m - d_l) h)
        el = np.exp(d * h)
        diff = M[:, :, :, None] - d[None, :, None, :]
        end = el[None, :, None, :] * h * _phi(diff * h)
        qk = np.einsum("kml,zkml->zkm", self.B, end) * self.live
        force = self.live * np.einsum("kml,kl->km", self.B, _phi(d * h)) * h
        Mz = np.where(np.abs(M) < 1e-9, 1e-9, M)
        Jk = (qk - force[None]) / Mz / h                    # class mean of the modes
        idx = np.arange(n)
        out[:, idx, idx] = np.einsum("km,zkm->zk", self.kV, Jk)
        T = np.matmul(self.Vi[1:], self.V[:-1])              # modes of class k-1 -> modes of class k
        y = np.zeros((len(z), S, n), complex)                 # modes at the end of class k-1
        y[:, :, 0] = qk[:, 0]
        for k in range(1, n):
            q = np.matmul(T[k - 1][None], y[:, :, :k])
            out[:, k, :k] = np.matmul((self.kV[k] * L[:, k])[:, None, :], q)[:, 0]
            y[:, :, :k] = E[:, k, :, None] * q
            y[:, :, k] = qk[:, k]
        return out


def r0_factor(model, K):
    """Spectral radius of K G(0) at the infection-free state; R0 = q * this."""
    n = len(K)
    A0, A1, kap, x0 = model
    # infection-free: a tiny spread of lam avoids a degenerate eigenbasis
    st = Steady(model, np.full(n, 1e-9))
    return np.abs(np.linalg.eigvals(K @ st.G(0)[0])).max()


def endemic(model, K, tol=1e-10):
    """Solve lam = K P(lam), K = q diag(sus) C: fixed point, then damped Newton in log(lam).
    Close to the reinfection threshold the short fixed-point phase is not enough: then a longer one."""
    for damp, its in ((0.5, 40), (1.0, 400)):
        lam = np.full(len(K), 0.3)
        for _ in range(its):
            lam = lam ** (1 - damp) * (K @ np.maximum(Steady(model, lam).P, 1e-300)) ** damp
        lam, st, ok = _newton(model, K, lam, tol)
        if ok:
            break
    return lam, st, ok


def _newton(model, K, lam, tol):
    n = len(K)
    st = Steady(model, lam)
    for _ in range(60):
        F = 1 - K @ st.P / lam
        if np.abs(F).max() < tol:
            return lam, st, True
        J = np.eye(n) - (K @ st.G(0)[0]).real
        step = np.clip(np.linalg.solve(J * lam[None, :], F * lam), -1, 1)      # step in log(lam)
        t = 1.0
        while True:
            new = lam * np.exp(-t * step)
            sn = Steady(model, new)
            if np.abs(1 - K @ sn.P / new).max() < np.abs(F).max() or t < 1e-3:
                break
            t /= 2
        lam, st = new, sn
    return lam, st, False


def det(st, K, z):
    """Phase and log modulus of det(I - K G(z)); no overflow."""
    return np.linalg.slogdet(np.eye(len(K)) - K[None] @ st.G(z))


GRID = np.concatenate([np.linspace(0, 12, 121)[1:], np.linspace(12, 60, 49)[1:]])


def winding(st, K, re=0.0, top=2000.0, npts=250):
    """Number of eigenvalues with real part > re (argument principle, refined until steps < 0.8 rad)."""
    while top < 1e5:                                 # go up until det is close to its limit 1
        f, m = det(st, K, np.array([re + 1j * top]))
        if abs(f[0] * np.exp(min(m[0], 50)) - 1) < 0.1:
            break
        top *= 2
    y = np.unique(np.concatenate([[0], np.linspace(0, 40, npts), np.geomspace(40, top, 60)]))
    old = np.seterr(divide="ignore", invalid="ignore", over="ignore")
    parts = [det(st, K, re + 1j * c) for c in np.array_split(y, 12)]
    f, m = (np.concatenate([p[i] for p in parts]) for i in (0, 1))
    for _ in range(14):
        ang = np.angle(f[1:] / f[:-1])
        bad = np.flatnonzero(np.abs(ang) > 0.8)
        if len(bad) == 0 or len(y) > 6000:
            break
        mid = (y[bad] + y[bad + 1]) / 2
        g, h = det(st, K, re + 1j * mid)
        y, f, m = np.insert(y, bad + 1, mid), np.insert(f, bad + 1, g), np.insert(m, bad + 1, h)
    np.seterr(**old)
    if not np.isfinite(m).all() or not np.all(np.abs(f) > .5):
        return -1, False
    ang = np.angle(f[1:] / f[:-1])
    ok = np.abs(ang).max() < 1.0 and abs(f[-1] * np.exp(m[-1]) - 1) < 0.3
    total = np.sum(ang) + np.angle(1 / f[-1])
    return int(round(-2 * total / (2 * np.pi))), bool(ok)


def leading(st, K, ymax=60.0, starts=6):
    """Oscillating eigenvalue with the largest real part among those reached from the imaginary axis.
    Newton (secant) on mu(z) = 1, mu = eigenvalue of K G(z) closest to 1."""
    y = GRID[GRID <= ymax]
    mats = K[None] @ st.G(1j * y)
    mu = np.linalg.eigvals(mats)
    near = np.abs(mu - 1).min(axis=1)
    loc = [i for i in range(len(y)) if (i == 0 or near[i] <= near[i - 1]) and (i == len(y) - 1 or near[i] <= near[i + 1])]
    loc = sorted(loc, key=lambda i: near[i])[:starts]
    best = None

    def f(z, last=0.0):                              # stay on the same branch of eigenvalues
        m = np.linalg.eigvals(K @ st.G(z)[0]) - 1
        return m[np.argmin(np.abs(m - last))]
    for i in loc:
        z0 = 1j * y[i]
        z1 = z0 * (1 + 1e-4) + 1e-4
        f0 = f(z0)
        f1 = f(z1, f0)
        for _ in range(40):
            if f1 == f0 or abs(f1) < 1e-11:
                break
            z2 = z1 - f1 * (z1 - z0) / (f1 - f0)
            if abs(z2 - z1) > 1:
                z2 = z1 + (z2 - z1) / abs(z2 - z1)
            if z2.real < -8:
                break
            z0, f0, z1 = z1, f1, z2
            f1 = f(z1, f1)
        if abs(f1) < 1e-8 and z1.imag > 1e-3 and (best is None or z1.real > best.real):
            best = z1
    return best


def bound(st, K, levels=(-.02, -.05, -.1, -.2, -.4, -.7, -1)):
    """Most negative level such that no eigenvalue lies to the right of it (argument principle).
    Far left of the axis the determinant is badly scaled; the search stops where the count fails."""
    best = 0.0
    for re in levels:
        n, ok = winding(st, K, re=re)
        if n != 0 or not ok:
            break
        best = re
    return best


def analyse(model, C, R0, sus=None, inf=None, count=True):
    """C in contacts per year. Returns dict with lam, leading eigenvalue, unstable count."""
    n = len(C)
    K = C * (np.ones(n) if inf is None else inf)[None, :] * (np.ones(n) if sus is None else sus)[:, None]
    K = K * (R0 / r0_factor(model, K))
    lam, st, ok = endemic(model, K)
    out = dict(lam=lam, st=st, K=K, ok=ok)
    out["z"] = leading(st, K)
    if count:
        out["unstable"], out["count_ok"] = winding(st, K)
        if out["z"] is None and out["unstable"] == 0:
            out["z"] = complex(bound(st, K), np.nan)  # Newton found nothing: only an upper bound
    return out
