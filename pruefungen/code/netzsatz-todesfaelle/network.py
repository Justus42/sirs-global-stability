"""Whole networks, original rates. Own code.
vdot SEED [noU]  : V' <= 0 with cities of type (A, kappa<=gamma, function of [R]), (B), (C) mixed, at random states
sim|path SEED    : simulated networks (A incl. kappa>gamma, B, C), extreme rates, starts near zero infection; distance at the end;
                   path: V itself along the way, cities (B), (C)
eig SEED         : largest real part of the linearisation at the endemic equilibrium, any rates (statement L)
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
np.seterr(all="ignore")
mode, seed = sys.argv[1], int(sys.argv[2]); ctl = sys.argv[3] if len(sys.argv) > 3 else ""
rng = np.random.default_rng(seed)
h = lambda q: q - 1 - np.log(q)
KEYS = "Lam mu nu al ka ga de da dy eta".split()


def one(kind, L):
    e = lambda c=L: np.exp(rng.uniform(-c, c))
    while True:
        p = dict(Lam=e(), mu=e() * np.exp(-rng.uniform(0, 4)), nu=e() * (rng.random() < .7), al=e(), ka=e() * (rng.random() < .85), ga=e(), de=e(), da=0., dy=0., eta=0.)
        if kind == "any":
            p.update(da=e() * (rng.random() < .7), dy=e() * (rng.random() < .7), eta=e() * (rng.random() < .7)); return p
        if kind == "C":
            p.update(de=0., da=e() * (rng.random() < .7), dy=e() * (rng.random() < .7), eta=e() * (rng.random() < .7)); return p
        if kind == "A":
            p["ka"] = min(p["ka"], p["ga"] * rng.random()); return p
        if kind == "A2":
            p["ka"] = p["ga"] * (1 + e()); return p
        p.update(da=e() * (rng.random() < .6), dy=e() * (rng.random() < .8))
        if rng.random() < .5: p.update(nu=0., eta=e())
        if p["ka"] * (p["al"] + p["ka"] + p["da"]) <= p["ka"] * (p["ga"] + p["dy"]) + p["al"] * p["ga"] and p["da"] + p["dy"] + p["eta"] > 0: return p


def net(kinds, L, R0=None):
    n = len(kinds); c = [one(k, L) for k in kinds]
    P = {k: np.array([q[k] for q in c]) for k in KEYS}
    P["r"], P["rho"], P["e"] = P["al"] + P["ka"] + P["mu"] + P["da"], P["ga"] + P["mu"] + P["dy"], P["de"] + P["mu"] + P["eta"]
    P["X"] = P["Lam"] * P["e"] / ((P["mu"] + P["nu"]) * P["e"] - P["de"] * P["nu"])
    WA, WI = [np.exp(rng.uniform(-L, L, (n, n))) * (rng.random((n, n)) < .6) for _ in range(2)]
    if rng.random() < .3: WA *= 0
    elif rng.random() < .3: WI *= 0
    B = WI if WI.any() or not WA.any() else WA
    for i in range(n): B[(i + 1) % n, i] += np.exp(rng.uniform(-L, L))   # irreducible ring
    K = P["X"][:, None] * (WA / P["r"] + WI * P["al"] / (P["r"] * P["rho"]))
    R0 = R0 or 1 + np.exp(rng.uniform(-3, 4))
    f = R0 / max(abs(np.linalg.eigvals(K))); P["WA"], P["WI"], P["R0"] = WA * f, WI * f, R0
    return P


def ratios(x, la, ly, WA, WI):
    """J_i/a_i and a_i/y_i from logarithms, no underflow of a or y"""
    da, dy = np.exp(np.minimum(la[None, :] - la[:, None], 690)), np.exp(np.minimum(ly[None, :] - la[:, None], 690))
    return x * (WA * da + WI * dy).sum(1), np.exp(np.minimum(la - ly, 690))


def field(P, S):
    x, a, y, z = S
    J = x * (P["WA"] @ a + P["WI"] @ y)
    return np.array([P["Lam"] - (P["mu"] + P["nu"]) * x + P["de"] * z - J, J - P["r"] * a, P["al"] * a - P["rho"] * y,
                     P["ka"] * a + P["ga"] * y + P["nu"] * x - P["e"] * z]), J


def equil(P):
    """fixed point of the increasing concave map f -> f"""
    M = P["WA"] / P["r"] + P["WI"] * P["al"] / (P["r"] * P["rho"])
    c = (P["ka"] + P["ga"] * P["al"] / P["rho"]) / P["r"]
    G0 = (1 - P["de"] * c / P["e"]) / ((P["mu"] + P["nu"]) - P["de"] * P["nu"] / P["e"])
    J = P["X"] / G0 * .999
    for _ in range(20000):
        f = M @ J; Jn = P["X"] * f / (1 + G0 * f)
        if np.max(abs(Jn / J - 1)) < 1e-15: break
        J = Jn
    # Newton polish in log J
    for _ in range(8):
        f = M @ J; Fv = np.log(P["X"] * f / (1 + G0 * f)) - np.log(J)
        Jac = (M * J) / (f * (1 + G0 * f))[:, None] - np.eye(len(J))
        J = J * np.exp(np.clip(np.linalg.solve(Jac, -Fv), -1, 1))
    x = P["X"] - G0 * J; f = M @ J; x = J / f
    a = J / P["r"]; y = P["al"] * a / P["rho"]; z = (P["ka"] * a + P["ga"] * y + P["nu"] * x) / P["e"]
    return np.array([x, a, y, z]), J


def slopeB(ze, l, n):
    b = 1 + n
    if n >= l: return 1 - 1 / ze
    if ze >= 1:
        m = b * (ze - 1); f = m / (1 + m) if l <= .5 or m <= 1 else 1 - 1 / (2 * m)
        return f / (1 + l)
    a = b * (1 - ze) / (1 + l)
    if n > 0: a = max(a, (b * (1 - ze) - 1) / n)
    return -a / ze


def prep(P, i, Eq, Js, kind):
    """constants of city i for U"""
    q = {k: P[k][i] for k in KEYS + ["r", "rho", "e", "X"]}; x, a, y, z = Eq[:, i]; q.update(xs=x, as_=a, ys=y, z=z, J=Js[i], kind=kind)
    if kind == "B":
        rh = q["de"] / (q["de"] + q["eta"]); py = rh * q["ga"] / (q["ga"] + q["dy"]); ph = (rh * q["ka"] + q["al"] * py) / (q["al"] + q["ka"] + q["da"])
        un = ph * a + py * y; G = ph * q["J"] / un
        q.update(rh=rh, py=py, ph=ph, psi=1 - ph, un=un, G=G, l=ph * x / un, n=rh * q["nu"] * x / un / G, zs=rh * z / un)
        k1 = max(0, 1 - (rh * q["ka"] / ph + q["mu"]) / G); rr, gm = q["r"] / G, q["rho"] / G; th = gm / rr
        q.update(rr=rr, th=th, eps=1 / (2 + (1 + q["l"]) * (1 + k1 * gm / (gm - th)**2)))
    if kind == "A":
        un = a + y; G = q["J"] / un; n1, d1 = (q["nu"] + q["mu"]) / G, q["de"] / G
        l = x / un; H = (n1 + d1) / (1 + d1); Pp = q["X"] / x - 1; b = 1 + n1 * l; zs = b / d1
        q.update(un=un, G=G, nu1=n1, d1=d1, l=l, H=H, p=Pp / (1 + Pp), R=1 + Pp, b=b, zs=zs, rr=q["r"] / G, th=q["rho"] / q["r"], eps=1 / (2 + l + zs))
    return q


def gA(Q, q):
    z = q["zs"] + Q
    if q["nu1"] <= 1 and Q > 0: return q["H"] * q["p"] * q["d1"] * Q / (1 + q["d1"] * Q)
    if q["nu1"] <= 1 and Q > -1 / q["d1"]: return q["b"] / (q["l"] * q["R"]) * Q / z
    return Q / z


def scaleA(q, S, zz):
    """maximiser A of Phi: roots of (7) on a grid of zeta, best value"""
    c = lambda lA: np.exp(lA) * S - (1 + q["l"] + q["zs"]) - q["psi"] * np.exp(lA) * zz * slopeB(np.exp(lA) * zz / q["zs"], q["l"], q["n"])
    lA0 = np.log((1 + q["l"] + q["zs"]) / S)
    w = abs(np.log(zz / q["zs"])) + abs(lA0) + 3
    gr = np.linspace(-w - 3, w + 3, 160); v = [c(t) for t in gr]
    best = None
    for k in range(159):
        if v[k] < 0 <= v[k + 1] or v[k] >= 0 > v[k + 1]:
            t = brentq(c, gr[k], gr[k + 1], xtol=1e-14); A = np.exp(t)
            val = (1 - A) * S / q["psi"] + (1 + q["l"] + q["zs"]) / q["psi"] * t + U0(q, A * zz)
            if best is None or val > best[1]: best = (A, val)
    return best


def U0(q, zz):
    f = lambda t: slopeB(np.exp(t), q["l"], q["n"]) * np.exp(t) * q["zs"]
    T = np.log(zz / q["zs"]); brk = [np.log1p(1 / (1 + q["n"]))]
    if q["n"] > 0:
        d = (1 + q["l"]) / ((1 + q["n"]) * (1 + q["l"] - q["n"])) if q["l"] > q["n"] else 9
        if d < 1: brk.append(np.log(1 - d))
    pts = [0] + sorted([t for t in brk if 0 < t / T < 1] if T else [], key=abs) + [T]
    return sum(quad(f, a_, b_, epsabs=1e-13, epsrel=1e-12)[0] for a_, b_ in zip(pts, pts[1:]))


def Lval(q, ev):
    w = lambda t: t / (1 + t) if t >= -1 + q["eps"] else -(1 - q["eps"]) / q["eps"]
    f = lambda s: w(q["th"] * (np.exp(s) - 1)); T = np.log(ev)
    pts = [0, T]
    if q["th"] > 1 - q["eps"]:
        t0 = np.log(1 - (1 - q["eps"]) / q["th"])
        if 0 < t0 / T < 1: pts = [0, t0, T]
    return sum(quad(f, a_, b_, epsabs=1e-13, epsrel=1e-12)[0] for a_, b_ in zip(pts, pts[1:])) / q["rr"]


def weights(P, Eq, Js):
    x, a, y, _ = Eq
    bA, bI = x[:, None] * P["WA"] * a, x[:, None] * P["WI"] * y
    B = (bA + bI) / Js[:, None]                     # stochastic; c J is its left fixed vector
    w, v = np.linalg.eig(B.T); u = np.real(v[:, np.argmin(abs(w - 1))]); u = u / u.sum()
    c = u / Js
    return c, c @ bI


def V_dot(P, cs, Eq, Js, c, qI, S, value=False, noU=False):
    dS, J = field(P, S); x, a, y, z = S; dx, da, dy, dz = dS
    parts = [c * (1 - Eq[0] / x) * dx, c * (1 - Eq[1] / a) * da, qI / (P["rho"] * Eq[2]) * (1 - Eq[2] / y) * dy]
    if value:
        GG = lambda q, s: s * h(q / s)
        Val = (c * GG(x, Eq[0]) + c * GG(a, Eq[1]) + qI / (P["rho"] * Eq[2]) * GG(y, Eq[2])).sum()
    for i, q in enumerate(cs):
        if noU or q["kind"] == "C": continue
        T = (a[i] / Eq[1, i]) / (y[i] / Eq[2, i]) - 1; t = q["th"] * T
        w = t / (1 + t) if t >= -1 + q["eps"] else -(1 - q["eps"]) / q["eps"]
        dL = w / q["rr"] * (da[i] / a[i] - dy[i] / y[i])
        W = c[i] * Js[i]
        if q["kind"] == "B":
            Sx = (q["ph"] * (x[i] + a[i]) + q["py"] * y[i] + q["rh"] * z[i]) / q["un"]; zz = q["rh"] * z[i] / q["un"]
            dSx = (q["ph"] * (dx[i] + da[i]) + q["py"] * dy[i] + q["rh"] * dz[i]) / q["un"]
            A, ph = scaleA(q, Sx, zz); g = slopeB(A * zz / q["zs"], q["l"], q["n"])
            parts += [np.array([W * q["ph"] / q["G"] * k]) for k in ((1 - A) / q["psi"] * dSx, A * g * q["rh"] * dz[i] / q["un"], dL)]
            if value: Val += W * q["ph"] / q["G"] * (ph + Lval(q, 1 + T))
        else:
            zz = (q["Lam"] / q["de"] + z[i]) / q["un"]; g = gA(zz - q["zs"], q)
            parts += [np.array([W / q["G"] * k]) for k in (g * dz[i] / q["un"], dL)]
            if value:
                T1 = zz - q["zs"]; pts = [0] + ([-1 / q["d1"]] if T1 < -1 / q["d1"] else []) + [T1]
                Val += W / q["G"] * (Lval(q, 1 + T) + sum(quad(lambda Q: gA(Q, q), a_, b_, epsabs=1e-13)[0] for a_, b_ in zip(pts, pts[1:])))
    d = sum(k.sum() for k in parts); sc = sum(abs(k).sum() for k in parts)
    return (d, sc, Val) if value else (d, sc)


def lin(P, Eq):
    """linearisation in relative variables"""
    x, a, y, z = Eq; m = len(x); f = P["WA"] @ a + P["WI"] @ y; Z = np.zeros((m, m)); d = np.diag
    JA, JI = x[:, None] * P["WA"], x[:, None] * P["WI"]
    Mx = np.block([[d(-(P["mu"] + P["nu"]) - f), -JA, -JI, d(P["de"])], [d(f), JA - d(P["r"]), JI, Z], [Z, d(P["al"]), -d(P["rho"]), Z], [d(P["nu"]), d(P["ka"]), d(P["ga"]), -d(P["e"])]])
    D = np.concatenate(Eq); return Mx * D[None, :] / D[:, None]


def ok(P, Eq): return np.isfinite(Eq).all() and (Eq > 0).all()


if mode == "vdot":
    nets = bad = st = 0; top = -9; mixed = 0
    while nets < 220:
        kinds = [rng.choice(["A", "B", "C"], p=[.25, .5, .25]) for _ in range(rng.integers(1, 5))]
        P = net(kinds, rng.choice([1., 2.5, 4.])); Eq, Js = equil(P)
        if not ok(P, Eq): continue
        cs = [prep(P, i, Eq, Js, k) for i, k in enumerate(kinds)]; c, qI = weights(P, Eq, Js)
        res = np.max(abs(field(P, Eq)[0]) / (P["r"] * Eq[1]))
        if res > 1e-9: continue
        nets += 1; mixed += len(set(kinds)) > 1; tb = -9
        for _ in range(24):
            S = Eq * np.exp(np.exp(-rng.uniform(-1.3, 5)) * rng.normal(size=Eq.shape))
            for i, k in enumerate(kinds):          # (A): total = Lam/mu, x <= X
                if k == "A":
                    S[0, i] = min(S[0, i], P["X"][i] * .999999); S[:, i] *= P["Lam"][i] / P["mu"][i] / S[:, i].sum()
                    S[0, i] = min(S[0, i], P["X"][i] * .999999); S[3, i] = P["Lam"][i] / P["mu"][i] - S[:3, i].sum()
            if not (S > 0).all(): continue
            d, sc = V_dot(P, cs, Eq, Js, c, qI, S, noU=ctl == "noU"); st += 1; tb = max(tb, d / sc)
        bad += tb > 1e-8; top = max(top, tb)
    print(f"vdot seed {seed} {ctl or 'theorem'}: {nets} networks ({mixed} mixed), {st} states, networks with V'>0: {bad}, largest V'/size {top:.1e}")

if mode in ("sim", "path"):
    import time; t0 = time.time(); done = far = fail = nV = up = longer = again = 0; ds = [0]
    while time.time() - t0 < 50 and done < (4000 if mode == "sim" else 200):
        L = rng.choice([1., 2., 3.]); m = rng.integers(1, 6)
        kinds = [rng.choice(["A", "A2", "B", "C"], p=[.15, .15, .5, .2] if mode == "sim" else [0, 0, .7, .3]) for _ in range(m)]
        P = net(kinds, L); Eq, Js = equil(P)
        if not ok(P, Eq): continue
        t_end = 40 / min(P["mu"].min(), P["r"].min(), P["rho"].min())
        S0 = Eq * np.exp(rng.normal(0, 1.5, Eq.shape))
        if rng.random() < .5: S0[1:3] *= np.exp(-rng.uniform(5, 25))         # almost no infection
        S0[3] *= rng.random() < .8                                          # sometimes no immunes
        # log variables for a, y so that small numbers stay exact
        t1 = time.time()

        def F(t, v):
            if time.time() - t1 > 5: raise TimeoutError
            v = v.reshape(4, m); S = np.array([v[0], np.exp(v[1]), np.exp(v[2]), v[3]]); d, _ = field(P, S)
            qa, qy = ratios(v[0], v[1], v[2], P["WA"], P["WI"])
            return np.array([d[0], qa - P["r"], P["al"] * qy - P["rho"], d[3]]).ravel()
        try: s = solve_ivp(F, (0, t_end), np.array([S0[0], np.log(S0[1]), np.log(S0[2]), S0[3]]).ravel(), method="LSODA", rtol=1e-8, atol=1e-9 * np.array([Eq[0], 1 + 0 * Eq[1], 1 + 0 * Eq[2], Eq[3]]).ravel(), dense_output=False)
        except TimeoutError: fail += 1; continue
        if s.status != 0: fail += 1; continue
        if not np.isfinite(s.y).all():       # predictor overflow while log a is far below -500: repeat with small steps
            t1 = time.time() + 30; again += 1
            s = solve_ivp(F, (0, t_end), s.y[:, 0], method="LSODA", rtol=1e-8, atol=1e-10, max_step=.5)
        E = s.y[:, -1].reshape(4, m); E = np.array([E[0], np.exp(E[1]), np.exp(E[2]), E[3]])
        dist = np.max(abs(E / Eq - 1))
        if not dist <= 1e-3:                       # too short? continue for 60 times the slowest linear time scale at the equilibrium
            slow = -np.linalg.eigvals(lin(P, Eq)).real.max(); longer += 1
            try: s2 = solve_ivp(F, (0, 60 / slow), s.y[:, -1], method="LSODA", rtol=1e-8, atol=1e-9 * np.array([Eq[0], 1 + 0 * Eq[1], 1 + 0 * Eq[2], Eq[3]]).ravel())
            except TimeoutError: fail += 1; continue
            E = s2.y[:, -1].reshape(4, m); E = np.array([E[0], np.exp(E[1]), np.exp(E[2]), E[3]]); dist = np.max(abs(E / Eq - 1))
        done += 1; ds.append(dist); far += not dist <= 1e-3
        if not dist <= 1e-3: print("   FAR", kinds, dist, {k: P[k].tolist() for k in KEYS}, P["WA"].tolist(), P["WI"].tolist())
        if "A" not in kinds and "A2" not in kinds and mode == "path":               # V along the path
            cs = [prep(P, i, Eq, Js, k) for i, k in enumerate(kinds)]; c, qI = weights(P, Eq, Js); vals = []
            for k in np.unique(np.linspace(1, len(s.t) - 1, 25).astype(int)):
                w = s.y[:, k].reshape(4, m); S = np.array([w[0], np.exp(w[1]), np.exp(w[2]), w[3]])
                if (S > 0).all(): vals.append(V_dot(P, cs, Eq, Js, c, qI, S, value=True)[2])
            vals = np.array(vals); nV += 1; up += (np.diff(vals) > 1e-8 * (1 + vals[:-1])).any(); assert vals.min() > -1e-9
    print(f"sim seed {seed}: {done} networks, needed a longer run: {longer}, repeated with small steps: {again}, not at equilibrium: {far}, stopped by the time limit or the solver {fail}, largest distance {max(ds):.1e}; V computed along {nV} paths, rising on {up}")

if mode == "eig":
    top = -np.inf; cnt = 0
    for _ in range(12000):
        m = rng.integers(1, 6); P = net(["any"] * m, rng.choice([1., 3., 5.])); Eq, Js = equil(P)
        if not ok(P, Eq): continue
        Mx = lin(P, Eq)
        w = np.linalg.eigvals(Mx); cnt += 1; top = max(top, w.real.max() / np.abs(np.diag(Mx)).min())
    print(f"eig seed {seed}: {cnt} networks with any rates, largest Re(eigenvalue)/slowest rate {top:.2e}")
