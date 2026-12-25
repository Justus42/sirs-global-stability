"""Reviewer's own check of the time-dependent statements (pull request 262).  Floating point, NO proof.

Part A: growth rates z of small disturbances of an equilibrium, as roots of W(z) = 1, by Newton
        iteration from many starts, cross-checked with the argument principle.
Part B: simulation along characteristics.  Scheme (different from the author's): Strang splitting,
        each step solves recovery, waning and infection exactly; force at the middle of the step by
        two corrector iterations.  It conserves s+i+r and keeps all shares >= 0.
"""
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
from multiprocessing import Pool
import numpy as np
from scipy.linalg import expm

# phases (length, b, g, w, h0, h1): weight h0 + h1*(remaining length of the phase)
SIMPLE = dict(ph=[(20, 1, 10, 0, 0, 0), (1, 2000, 0, 0, 0, 0), (1, 1, 0, 10, 0, 0), (2, 1, 10, 0, 0, 0), (3, 1, 10, 0, 0, 200 / 9)], mu=0, k=1, V=None)
FIVE = [(2, 1, 1, .001, 1e-5, 0), (.3, .001, .001, 30, 1e-5, 0), (.3, .001, 30, .001, 1e-5, 0), (1, .01, .5, .001, 1, 0), (3, .001, .5, .001, 1e-5, 0)]
MOSQ = dict(ph=FIVE, mu=.01, k=3.1134, V=2000, muv=20)
NONE = dict(ph=FIVE, mu=.01, k=320, V=None)


def W(m, J, z):
    z = np.atleast_1d(np.asarray(z, complex))
    v = np.zeros((len(z), 8), complex)
    v[:, 0] = 1
    tot = np.zeros(len(z), complex)
    for L, b, g, w, h0, h1 in m["ph"]:
        A = np.array([[-J * b, 0, w], [J * b, -g, 0], [0, g, -w]]) - m["mu"] * np.eye(3)
        M = np.zeros((len(z), 8, 8), complex)
        M[:, :3, :3] = A
        M[:, 3:6, 3:6] = A - z[:, None, None] * np.eye(3)
        M[:, 3, 0], M[:, 4, 0] = -b, b
        M[:, 6, 4] = M[:, 7, 6] = 1
        v[:, 6:] = 0
        v = (expm(M * L) @ v[:, :, None])[:, :, 0]
        tot += h0 * v[:, 6] + h1 * v[:, 7]
    if m["V"] is None:
        return m["k"] * tot
    lam = m["muv"] * J / (m["V"] - J)
    return m["k"] * (m["V"] - J) * tot / (z + lam + m["muv"])


def equilibrium(m, lo, hi):
    def G(J):
        x = np.array([1., 0, 0])
        tot = 0
        for L, b, g, w, h0, h1 in m["ph"]:
            M = np.zeros((5, 5))
            M[:3, :3] = np.array([[-J * b, 0, w], [J * b, -g, 0], [0, g, -w]]) - m["mu"] * np.eye(3)
            M[3, 1] = M[4, 3] = 1
            y = expm(M * L) @ np.r_[x, 0, 0]
            x, tot = y[:3], tot + h0 * y[3] + h1 * y[4]
        return m["k"] * tot - (J if m["V"] is None else m["muv"] * J / (m["V"] - J))
    a = G(lo)
    for _ in range(60):
        mid = (lo + hi) / 2
        if G(mid) * a > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def growth(args):
    name, m, lo, hi = args
    J = equilibrium(m, lo, hi)
    X, Y = np.meshgrid(np.linspace(-.5, 4, 10), np.linspace(0, 40, 81))
    z = (X + 1j * Y).ravel()
    for _ in range(40):
        f, f1 = W(m, J, z) - 1, W(m, J, z + 1e-6)
        dz = f / ((f1 - 1 - f) / 1e-6)
        dz *= np.minimum(1, .5 / np.maximum(abs(dz), 1e-300))
        z = z - dz
        z = z[np.isfinite(z) & (abs(z) < 300) & (z.real > -3)]
    z = z[abs(W(m, J, z) - 1) < 1e-8]
    r = []
    for x in sorted(z, key=lambda x: -x.real):
        x = complex(x.real, abs(x.imag) if abs(x.imag) > 1e-7 else 0)
        if all(abs(x - y) > 1e-5 for y in r):
            r.append(x)
    n = sum((2 if x.imag else 1) for x in r if x.real > 0)
    # argument principle on the half disc, using W(conj z) = conj W(z)
    R = 150.
    path = np.r_[1j * np.linspace(R, 0, 6001), np.linspace(0, R, 601)[1:]]     # down the axis, out along the real line
    arc = R * np.exp(1j * np.linspace(0, np.pi / 2, 1501))[1:]
    f = W(m, J, np.r_[path, arc]) - 1
    d = np.angle(f[1:] / f[:-1])
    cnt = (d[:6000].sum() + d[6600:].sum()) / np.pi    # axis + arc, doubled by symmetry
    d = np.r_[d[:6000], d[6600:]]
    out = f"{name}: J = {J:.8g}; growing disturbances: {n} (roots), {cnt:.2f} (argument principle, largest step {abs(d).max():.2f})\n"
    return out + "      leading z: " + ", ".join(f"{x.real:.4f}{'+-%.4fi' % x.imag if x.imag else ''}" for x in r[:4])


def simulate(args):
    name, m, n, J0, prof, T, wins = args
    d = 1 / n
    b, g, w, H = [], [], [], []
    for L, b_, g_, w_, h0, h1 in m["ph"]:
        c = round(L * n)
        rem = L - (np.arange(c) + .5) * d
        b += [b_] * c; g += [g_] * c; w += [w_] * c; H += list(h0 + h1 * rem)
    b, g, w, H = map(np.array, (b, g, w, H))
    N = len(b)
    H = H * np.exp(-m["mu"] * (np.arange(N) + .5) * d) * d * m["k"]
    eg, ew = np.exp(-g * d / 2), np.exp(-w * d / 2)

    def advance(s, i, r, J, k=slice(None)):
        s, r = s + r * (1 - ew[k]), r * ew[k]
        i, r = i * eg[k], r + i * (1 - eg[k])
        e = np.exp(-J * b[k] * d)
        s, i = s * e, i + s * (1 - e)
        i, r = i * eg[k], r + i * (1 - eg[k])
        s, r = s + r * (1 - ew[k]), r * ew[k]
        return s, i, r

    s, i, r = np.ones(N), np.zeros(N), np.zeros(N)
    if prof is not None:
        x = (1., 0., 0.)
        for k in range(N):
            s[k], i[k], r[k] = x
            x = advance(*x, prof, k)
    J = J0
    rec = np.empty(round(T * n))
    for t in range(len(rec)):
        Jm = J                              # force at the middle of the step
        for _ in range(3):
            s1, i1, r1 = advance(s, i, r, Jm)
            f = H @ (i + i1) / 2
            if m["V"] is None:
                Jm = Jn = f if (prof is not None or t * d > 2) else J0   # uninfected start: J0 imposed for 2 time units
            else:
                a = f + m["muv"]
                Jn = f * m["V"] / a + (J - f * m["V"] / a) * np.exp(-a * d)
                Jm = (J + Jn) / 2
        J = Jn
        rec[t] = J
        s[1:], i[1:], r[1:] = s1[:-1], i1[:-1], r1[:-1]
        s[0], i[0], r[0] = 1, 0, 0
    txt = []
    for a, c in wins:
        x = rec[round(a * n):round(c * n)]
        txt.append(f"[{a},{c}]: {x.min():.4g}..{x.max():.4g}")
    x = rec[len(rec) // 2:]
    per = ""
    if x.max() > 1.5 * x.min():
        up = np.nonzero((x[:-1] < 1) & (x[1:] >= 1))[0]
        big = np.diff(up) * d
        per = f"; upward crossings of J = 1 every {big.min():.2f}..{big.max():.2f}" if len(big) else ""
    return f"{name}, 1/{n}, J(0) = {J0}, start {'uninfected' if prof is None else 'profile ' + str(prof)}: " + "  ".join(txt) + per


def main():
    with Pool(4) as p:
        print("PART A: small disturbances", flush=True)
        jobs = [("simple", SIMPLE, .0001, .0025), ("simple", SIMPLE, .0025, .2), ("simple", SIMPLE, .2, 8),
                ("five stages, mosquitoes", MOSQ, .01, 1), ("five stages, mosquitoes", MOSQ, 1, 10), ("five stages, mosquitoes", MOSQ, 10, 1000),
                ("five stages, none, kappa 320", NONE, .01, 1), ("five stages, none, kappa 320", NONE, 1, 10), ("five stages, none, kappa 320", NONE, 10, 1000)]
        for x in p.imap(growth, jobs):
            print(x, flush=True)
        print("PART B: simulations, range of J in time windows", flush=True)
        W5 = [(0, 20), (100, 150), (250, 300)]
        jobs = [("five/mosq", MOSQ, n, J0, pr, 300, W5) for n in (50, 100) for J0, pr in
                ((.001, None), (.3, None), (30, None), (1000, None), (2.25, 2.25), (2.4, 2.4), (.8, .8), (15, 15))]
        jobs += [("five/none", NONE, 50, J0, pr, 300, W5) for J0, pr in ((.01, None), (100, None), (1.6, 1.6), (1.85, 1.85))]
        WS = [(0, 60), (200, 300), (500, 600)]
        jobs += [("simple", SIMPLE, 20, J0, pr, 600, WS) for J0, pr in
                 ((.00128, .00128), (.0054, .0054), (.6308, .6308), (.05, .05), (3., 3.), (.001, None), (20., None))]
        # finer steps, started away from the equilibria so that the wave is reached early
        jobs += [("simple", SIMPLE, n, 3., 3., 150, [(0, 60), (60, 150)]) for n in (40, 80, 160)]
        for x in p.imap(simulate, jobs):
            print(x, flush=True)


if __name__ == "__main__":
    main()
