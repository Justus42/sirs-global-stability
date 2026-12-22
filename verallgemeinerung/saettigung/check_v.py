"""V' along the model, computed directly from the vector field, for random networks.

Cities are of type A (SIRS), I (two stages, kappa <= gamma, SEIRS included) or II (a random graph of
stages with equal recovery rate).  Force of infection  F_i = G_i( sum_q W_iq g_iq(I_q) ).
  python3 check_v.py MODE SEED SECONDS     MODE = saturating | power | linear | convex
`power` uses y^p with p < 1 (infinite slope at 0).  `convex` is the control: g grows faster than linearly.
Also compares V' with the formula of SATZ.md, step 1 plus the return part (types A and II).
"""
import sys, time
import numpy as np

mode, seed, secs = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed)
h = lambda r: r - 1 - np.log(r)


def random_g(kind):
    c = 10 ** rng.uniform(-1, 3)
    if kind == "linear": return lambda y: y
    if kind == "power":
        p = rng.uniform(.1, 1); return lambda y: y ** p
    if kind == "convex":
        p = rng.uniform(1.2, 3); return lambda y: y ** p
    k = rng.integers(4)
    if k == 0: return lambda y: y / (1 + c * y)
    if k == 1: return lambda y: -np.expm1(-c * y)
    if k == 2: return lambda y: np.log1p(c * y)
    return lambda y: np.minimum(y, 1 / c)          # flat above 1/c, not differentiable


def city():
    """rates of one city: entry b, transfer t[p,q], recovery rho, all >= 0"""
    r = lambda lo=-1.5, hi=1.5: 10 ** rng.uniform(lo, hi)
    ty = rng.choice(["A", "I", "II"])
    mu, de = rng.choice([0, 1]) * r(), r()
    if ty == "A": K, b, t, rho = 1, np.ones(1), np.zeros((1, 1)), np.array([r()])
    elif ty == "I":
        ga = r(); K, b, t, rho = 2, np.array([1., 0]), np.array([[0, r()], [0, 0]]), np.array([rng.choice([0, 1]) * rng.random() * ga, ga])
    else:
        K = int(rng.integers(2, 5)); b = rng.dirichlet(np.ones(K)); rho = np.full(K, r())
        t = np.where(rng.random((K, K)) < .5, 10 ** rng.uniform(-1.5, 1.5, (K, K)), 0); np.fill_diagonal(t, 0)
    return dict(ty=ty, K=K, b=b, t=t, rho=rho, mu=mu, de=de)


def network():
    n = int(rng.integers(1, 5)); C = [city() for _ in range(n)]
    off = np.concatenate([[0], np.cumsum([c["K"] for c in C])]); m = off[-1]
    for c in C:
        R = c["rho"] + c["mu"] + c["t"].sum(1); c["R"] = R
        c["k"] = np.linalg.solve(np.diag(R) - c["t"].T, c["b"])         # I* = k J*
        c["zk"] = c["rho"] @ c["k"] / (c["de"] + c["mu"])
        c["T"] = c["k"].sum() + c["zk"]
        c["use"] = c["k"] > 1e-12
    W = np.where(rng.random((n, m)) < .5, 10 ** rng.uniform(-1.5, 1.5, (n, m)), 0)
    for i in range(n):                                                  # ring, so irreducible
        j = (i + 1) % n; W[i, off[j]] = max(W[i, off[j]], .1) if C[j]["use"][0] else W[i, off[j]]
        q = off[j] + int(np.argmax(C[j]["k"])); W[i, q] = max(W[i, q], .1)
    kind = lambda: rng.choice(["linear", "saturating"]) if mode == "saturating" else mode
    g = [[random_g(kind()) for _ in range(m)] for _ in range(n)]
    outer = [random_g("saturating" if mode == "saturating" and rng.random() < .3 else "linear") for _ in range(n)]
    # equilibrium with prescribed J*: scale W so that F_i* = J*/x*
    J = np.array([rng.uniform(.02, .98) / c["T"] for c in C])
    x = 1 - J * np.array([c["T"] for c in C]); I = np.concatenate([c["k"] * j for c, j in zip(C, J)])
    lam = J / x                                                         # wanted force
    scale = []
    for i in range(n):
        gi = np.array([W[i, q] * g[i][q](I[q]) if W[i, q] else 0. for q in range(m)])
        s0 = 10 ** rng.uniform(-1, 1)                                   # inner sum at equilibrium
        W[i] *= s0 / gi.sum(); scale.append(lam[i] / outer[i](s0))
    return n, C, off, m, W, g, outer, np.array(scale), J, x, I


def parts(net, xs, Is, zs):
    n, C, off, m, W, g, outer, scale, J, X, I = net
    inner = lambda i, S: sum(W[i, q] * g[i][q](S[..., q]) for q in range(m) if W[i, q])
    F = np.stack([scale[i] * outer[i](inner(i, Is)) for i in range(n)], -1)
    share = np.array([[W[i, q] * g[i][q](I[q]) if W[i, q] else 0. for q in range(m)] for i in range(n)])
    share /= share.sum(1, keepdims=True)
    M = np.array([[J[i] * share[i, off[j]:off[j + 1]].sum() for j in range(n)] for i in range(n)])
    A = M.T - np.diag(M.sum(1)); A[-1] = 1; c = np.linalg.solve(A, np.r_[np.zeros(n - 1), 1])
    beta = (c * J)[:, None] * share; Q = beta.sum(0); B = c * J
    dV = 0.; formula = 0.; ok = True
    for i in range(n):
        ci = C[i]; sl = slice(off[i], off[i + 1]); K = ci["K"]; mu, de = ci["mu"], ci["de"]; d = de + mu
        x, z, S = xs[:, i], zs[:, i], Is[:, sl]; Xi, Zi, Ii = X[i], ci["zk"] * J[i], I[sl]
        inc = x * F[:, i]; dx = mu * (1 - x) + de * z - inc
        dS = ci["b"] * inc[:, None] + S @ ci["t"] - S * ci["R"]; dz = S @ ci["rho"] - d * z
        Fl = ci["R"] * Ii; pi0 = ci["b"] * J[i] / np.where(Fl > 0, Fl, 1); pi = (ci["t"].T * Ii) / np.where(Fl > 0, Fl, 1)[:, None]
        u_ = ci["use"]; v = np.zeros(K); v[u_] = np.linalg.solve((np.eye(K) - pi.T)[np.ix_(u_, u_)], Q[sl][u_])
        G1 = lambda q, qs, qd: (1 - qs / q) * qd
        dV = dV + c[i] * G1(x, Xi, dx)
        e = S[:, u_] / Ii[u_]; dV = dV + (v[u_] / Fl[u_] * G1(S[:, u_], Ii[u_], dS[:, u_])).sum(1)
        D = c[i] * de * Zi; s, u = x / Xi, z / Zi
        ret = np.log(s) - u + u / s
        if ci["ty"] == "I":
            al, ka, ga = ci["t"][0, 1], ci["rho"][0], ci["rho"][1]; a, y = Ii; r = ci["R"][0]; gg = ci["R"][1]
            MM = a + y; p = ka * a / (ka * a + ga * y); th = a / MM - p; k = th * MM
            ep, ve = S[:, 0] / a, S[:, 1] / y; dep, dve = dS[:, 0] / a, dS[:, 1] / y
            w = (1 - th) * ve + th * ep
            dV = dV + k * D / (gg * y) * G1(S[:, 1], y, dS[:, 1]) + D * MM / (d * Zi) * G1(z, Zi, dz) \
                + B[i] / ((1 - th) * r) * (((1 - th) * dve + th * dep) / w - (1 - th) * dve / ve - th * dep / ep)
            ok = False
        else:
            N = Ii.sum(); dV = dV + D * N / (d * Zi) * G1(z, Zi, dz)
            H = (1 - x) * (h(u / s) + h(1 / u)) + x * h(1 / s)
            j = inc / J[i]
            net_ = (v[u_] * pi0[u_] * h(j[:, None] / e)).sum(1) + (v[u_][None, :, None] * pi[np.ix_(u_, u_)][None] * h(e[:, None, :] / e[:, :, None])).sum((1, 2))
            phi = F[:, i] * X[i] / J[i]
            formula = formula + B[i] * h(phi) - (Q[sl][u_] * h(e)).sum(1) - net_ - c[i] * mu * (h(1 / s) + Xi * h(s)) - D * H
    return dV, formula if ok else None, c


t0 = time.time(); nets = bad = states = 0; worst = -np.inf; err = 0.
while time.time() - t0 < secs:
    net = network(); n, C, off, m = net[:4]; J, X, I = net[8:]
    N = 1500; xs, zs, Is = np.empty((N, n)), np.empty((N, n)), np.empty((N, m))
    small = 10 ** rng.uniform(-4, 0, (N, 1))
    for i in range(n):
        K = C[i]["K"]; E = np.r_[X[i], I[off[i]:off[i + 1]], C[i]["zk"] * J[i]]
        far = rng.dirichlet(np.full(K + 2, .4), N) + 1e-9; far /= far.sum(1, keepdims=True)
        P = np.where(rng.random((N, 1)) < .5, far, (1 - small) * E + small * far)
        P = np.maximum(P, 1e-9); P /= P.sum(1, keepdims=True)
        xs[:, i], Is[:, off[i]:off[i + 1]], zs[:, i] = P[:, 0], P[:, 1:-1], P[:, -1]
    dV, fo, c = parts(net, xs, Is, zs); size = np.abs(dV) + c.max() * J.max()
    nets += 1; states += N; r = (dV / size).max(); worst = max(worst, r); bad += r > 1e-9
    if fo is not None: err = max(err, (np.abs(dV - fo) / (1e-300 + size)).max())
print(f"{mode:11s} seed {seed}: {nets} networks, {states} states, V' > 0 in {bad} networks, largest V'/size {worst:.2e}, formula error {err:.1e}")
