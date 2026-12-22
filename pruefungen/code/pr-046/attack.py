"""Search for counterexamples INSIDE the hypotheses (floating point): networks of type I and II(P) cities.
(1) linear stability of the endemic equilibrium, random plus local maximisation; (2) trajectories from starts with almost no
infection and from starts far away.  Control for both: the three-stage chain of section 5 put into the same code."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
rng = np.random.default_rng(461)


def p1(m, r, de):
    lo, hi = r[0], (r[1] if len(r) > 1 else r[0] + de + 1)
    for _ in range(200):
        c = (lo + hi) / 2
        lo, hi = (c, hi) if 1 - de * (m / (c - r)).sum() < 0 else (lo, c)
    return lo


def decode(kinds, th):
    """parameter vector -> cities; the hypotheses hold by construction or None is returned."""
    it = iter(th); ex = lambda: np.exp(np.clip(next(it), -7, 7)); cs = []
    for k, mu0 in kinds:
        if k == 1:
            al, ga, de = ex(), ex(), ex(); ka = ga / (1 + ex())
            c = dict(b=np.array([1., 0]), t=np.array([[0, al], [0, 0]]), rho=np.array([ka, ga]), de=de)
        elif k == 0:
            c = dict(b=np.array([1., 0, 0]), t=np.diag([300., 1], 1), rho=np.array([0, 0, 1.]), de=1.)
        else:                                       # classes: k-2 of them, 3 stages each in a chain
            K = k - 1
            r = np.cumsum([ex() for _ in range(K)]); m = np.array([ex() for _ in range(K)]); m /= m.sum(); de = ex()
            if p1(m, r, de) <= de:
                return None
            n = 3 * K; t = np.zeros((n, n)); b = np.zeros(n)
            for q in range(K):
                b[3 * q] = m[q]; t[3 * q, 3 * q + 1] = ex(); t[3 * q + 1, 3 * q + 2] = ex()
            c = dict(b=b, t=t, rho=np.repeat(r, 3), de=de)
        c["mu"] = mu0 * ex() if k else 0.
        c["x"] = 1 / 1.07 if k == 0 else 1 / (1 + ex())
        cs.append(c)
    N = sum(len(c["b"]) for c in cs)
    W = np.array([[ex() if k[0] else 0. for _ in range(N)] for k in kinds])
    return cs, W


def finish(kinds, cs, W, mask):
    n = len(cs); off = np.cumsum([0] + [len(c["b"]) for c in cs]); N = off[-1]
    if kinds[0][0] == 0:
        W = np.eye(1, N)
    W = W * mask
    Ist = np.zeros(N); A = np.zeros((N, N)); B = np.zeros((N, n)); Rh = np.zeros((n, N)); zs = np.zeros(n); J = np.zeros(n)
    for i, c in enumerate(cs):
        s = slice(off[i], off[i + 1])
        A[s, s] = c["t"].T - np.diag(c["rho"] + c["mu"] + c["t"].sum(1)); B[s, i] = c["b"]; Rh[i, s] = c["rho"]
        u = np.linalg.solve(-A[s, s], c["b"]); zu = c["rho"] @ u / (c["de"] + c["mu"])
        J[i] = (1 - c["x"]) / (u.sum() + zu); Ist[s] = u * J[i]; zs[i] = zu * J[i]
    x = np.array([c["x"] for c in cs]); W = W * (J / x / (W @ Ist))[:, None]
    one = np.array([[off[i] <= q < off[i + 1] for q in range(N)] for i in range(n)], float)
    dm = np.array([c["de"] + c["mu"] for c in cs])
    return dict(A=A, B=B, Rh=Rh, W=W, one=one, dm=dm, I=Ist, z=zs, x=x, f=J / x, N=N, n=n)


def rhs(m, w):
    I, z = w[:m["N"]], w[m["N"]:]
    x = 1 - m["one"] @ I - z
    return np.r_[m["A"] @ I + m["B"] @ (x * (m["W"] @ I)), m["Rh"] @ I - m["dm"] * z]


def growth(m):
    N, n = m["N"], m["n"]; M = np.zeros((N + n, N + n))
    M[:N, :N] = m["A"] + m["B"] @ (m["x"][:, None] * m["W"] - m["f"][:, None] * m["one"])
    M[:N, N:] = -m["B"] * m["f"]
    M[N:, :N] = m["Rh"]; M[N:, N:] = -np.diag(m["dm"])
    ev = np.linalg.eigvals(M); k = ev.real.argmax()
    return ev[k].real / (abs(ev[k]) + 1e-12)       # scale free: cos of the angle, > 0 iff unstable


def setup():
    kinds = [(rng.choice([1, 1, 2, 3, 4]), rng.random() < .4) for _ in range(rng.integers(1, 5))]
    N = sum(2 if k == 1 else 3 * (k - 1) for k, _ in kinds); n = len(kinds)
    mask = (rng.random((n, N)) < .35).astype(float)
    o = np.cumsum([0] + [2 if k == 1 else 3 * (k - 1) for k, _ in kinds])
    for i in range(n):
        j = (i + 1) % n; mask[i, rng.integers(o[j], o[j + 1])] = 1
    dim = sum(6 if k == 1 else 5 * (k - 1) + 3 for k, _ in kinds) + n * N
    return kinds, mask, dim


if __name__ == "__main__":
    kc = [(0, 0)]; ctrl = finish(kc, *decode(kc, []), np.ones((1, 3)))
    assert abs(rhs(ctrl, np.r_[ctrl["I"], ctrl["z"]])).max() < 1e-12
    print("control, chain of section 5: cos =", growth(ctrl))
    worst = -1; tried = 0; pool = []
    while tried < 40000:
        kinds, mask, dim = setup(); th = rng.normal(size=dim) * rng.choice([.5, 1.5, 3])
        d = decode(kinds, th)
        if d is None:
            continue
        m = finish(kinds, *d, mask); assert abs(rhs(m, np.r_[m["I"], m["z"]])).max() < 1e-7
        tried += 1; G = growth(m); pool.append((G, tried, kinds, mask, th)); worst = max(worst, G)
        if len(pool) > 400:
            pool = sorted(pool, key=lambda t: -t[0])[:60]
    print(f"random: {tried} networks inside the hypotheses, unstable: {sum(p[0] > 1e-9 for p in pool)}, largest cos {worst:.3e}")
    best = -1; bad = 0
    for G, _, kinds, mask, th in sorted(pool, key=lambda t: -t[0])[:40]:
        def obj(t):
            d = decode(kinds, t)
            return 1. if d is None else -growth(finish(kinds, *d, mask))
        for _ in range(2):
            s = minimize(obj, th, method="Nelder-Mead", options=dict(maxfev=2500, adaptive=True)); th = s.x
        best = max(best, -s.fun); bad += -s.fun > 1e-9
    print(f"local maximisation from the 40 worst: unstable {bad}, largest cos {best:.3e}")
    # trajectories
    def ends(m, w0, T):
        s = solve_ivp(lambda t, w: rhs(m, w), (0, T), w0, method="LSODA", rtol=1e-9, atol=1e-14)
        q = np.r_[m["I"], m["z"]]
        return abs(s.y[:, -1] - q).max(), s
    print("control trajectory (section 5): distance from equilibrium at t = 3000:", ends(ctrl, np.r_[ctrl["I"], ctrl["z"]] * .98, 3000)[0])
    done = far = slow = 0; mx = 0
    while done < 400:
        kinds, mask, dim = setup(); d = decode(kinds, rng.normal(size=dim))
        if d is None:
            continue
        m = finish(kinds, *d, mask); N, n = m["N"], m["n"]
        if done % 2:                                 # almost no infection, in one stage of one city, elsewhere all immune
            w0 = np.zeros(N + n); w0[N:] = rng.choice([0, .5, 1.], size=n) * (1 - 1e-6)
            q = rng.integers(N) if mask.sum(0).all() else rng.choice(np.flatnonzero(mask.sum(0))); w0[q] = 1e-8
        else:
            p = [rng.dirichlet(np.ones(int(m["one"][i].sum()) + 2) * .3) for i in range(n)]
            w0 = np.r_[np.concatenate([v[:-2] for v in p]), [v[-2] for v in p]]
        T = 2000.
        e = ends(m, w0, T)[0]
        if e > 1e-5:
            slow += 1; e = ends(m, w0, 60000.)[0]
        far += e > 1e-5; mx = max(mx, e); done += 1
    print(f"trajectories: {done}, not at the equilibrium: {far} (needed longer time: {slow}), largest distance {mx:.1e}")
