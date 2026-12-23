"""V' <= 0 on whole networks in the original rates (births included), cities with kappa <= gamma or delta = 0, and simulations.

V' is computed from the gradient of V and the model, not from the proof.  Usage: network.py SEED
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

np.seterr(all="ignore")


def network(rng, n, L):
    """rates of n cities, contact matrices, endemic equilibrium with given x*"""
    al, ga, de = np.exp(rng.uniform(-L, L, (3, n)))
    ka = ga * np.where(rng.random(n) < 0.3, 0, rng.random(n))
    nu = np.exp(rng.uniform(-L, L, n)) * (rng.random(n) < 0.85)
    life = rng.random(n) < 0.3                     # lifelong immunity: delta = 0, any kappa
    de = np.where(life, 0, de)
    ka = np.where(life, ga * np.exp(rng.uniform(-L, L, n)), ka)
    nu = np.where(life, np.maximum(nu, np.exp(-L)), nu)
    A, r = nu + de, al + ka
    x = 1 / (1 + np.exp(rng.uniform(-L, L, n)))
    J = A * (1 - x) / (1 + de * (1 / r + al / (r * ga)))
    a, y = J / r, al * J / (r * ga)
    W = np.exp(rng.uniform(-3, 3, (n, 2 * n)))
    which = rng.random()
    if which < 0.3:
        W[:, n:] = 0                               # only the first stage infects
    elif which > 0.8:
        W[:, :n] = 0                               # only the second stage infects
    W *= (J / x / (W @ np.r_[a, y]))[:, None]
    return dict(n=n, al=al, ka=ka, ga=ga, de=de, nu=nu, A=A, r=r, x=x, a=a, y=y, J=J, W=W)


def weights(c):
    """c_i with sum over the stages of city j of beta equal to c_j J_j*, and the stage weights v_a, v_y"""
    b = c["x"][:, None] * c["W"] * np.r_[c["a"], c["y"]]
    n = c["n"]
    M = (b[:, :n] + b[:, n:]) / c["J"][:, None]     # row sums 1
    w, vec = np.linalg.eig((M.T))
    v = np.abs(np.real(vec[:, np.argmax(np.real(w))]))      # v = c_i J_i*
    ci = v / c["J"]
    return ci, v, ci @ b[:, n:]


def field(c, X):
    x, a, y = X
    J = x * (c["W"] @ np.r_[a, y])
    return np.array([c["A"] * (1 - x) - c["de"] * (a + y) - J, J - c["r"] * a, c["al"] * a - c["ga"] * y])


def vdot(c, w, X, change=None):
    """V' and the sum of the absolute values of its parts"""
    ci, B, Qy = w
    x, a, y = X
    dx, da, dy = field(c, X)
    s, e, v = x / c["x"], a / c["a"], y / c["y"]
    parts = [ci * (1 - 1 / s) * dx, B / c["J"] * (1 - 1 / e) * da, Qy / (c["ga"] * c["y"]) * (1 - 1 / v) * dy]
    G = c["r"] * c["ga"] / (c["al"] + c["ga"])
    I = c["a"] + c["y"]
    de, nu, P = c["de"] / G, c["nu"] / G, 1 / c["x"] - 1
    H = (nu + de) / (1 + de)
    p, l = P / (1 + P), 1 / (H * P)
    zs = np.where(de > 0, (1 + nu * l) / de, 1.0)
    Q = np.where(de > 0, -((x - c["x"]) + (a - c["a"]) + (y - c["y"])) / I, 0)
    q = de * Q
    neg = np.where((nu <= 1) & (q > -1), (1 + nu * l) / (l * (1 + P)), 1.0) * Q / (zs + Q)
    pos = np.where(nu <= 1, H * p * q / (1 + q), Q / (zs + Q))
    g = np.where(Q < 0, neg, pos)
    t, eps = c["ga"] / c["r"] * (e / v - 1), 1 / (2 + l + zs)
    ww = np.where(t >= -1 + eps, t / (1 + t), -(1 - eps) / eps)
    dL = ww / c["r"] * (da / a - dy / y)
    dS = g * -(dx + da + dy) / I / G
    if change == "without S":
        dS = 0 * dS
    if change == "without L":
        dL = 0 * dL
    parts += [B * dL, B * dS]
    return sum(q.sum() for q in parts), sum(np.abs(q).sum() for q in parts), (Q > -zs).all()


seed = int(sys.argv[1])
rng = np.random.default_rng(seed)
for change in (None, "without S", "without L"):
    tested = bad = nets = 0
    worst = 1
    for k in range(400):
        c = network(rng, rng.integers(1, 5), rng.choice([1.5, 4]))
        w = weights(c)
        hit = False
        for j in range(150):
            sc = rng.choice([0.03, 0.3, 1, 3])
            X = np.array([c["x"], c["a"], c["y"]]) * np.exp(sc * rng.normal(size=(3, c["n"])))
            X[0] = np.minimum(X[0], 1)
            f, scale, inside = vdot(c, w, X, change)
            if inside:
                tested += 1
                worst = min(worst, -f / scale)
                hit |= f > 1e-9 * scale
        nets += hit
    print(f"V' on 400 networks {change or 'as in SATZ.md':16s} states {tested}  networks with V' > 0: {nets}  min -V'/scale {worst:.1e}", flush=True)
far = 0
for k in range(60):
    c = network(rng, rng.integers(1, 5), 1.5)
    n = c["n"]
    N0 = rng.dirichlet(np.ones(3), n).T * rng.random(n)
    sol = solve_ivp(lambda t, X: field(c, X.reshape(3, n)).ravel(), (0, 3000), N0.ravel(), method="LSODA", rtol=1e-9, atol=1e-13)
    d = np.abs(sol.y[:, -1] / np.r_[c["x"], c["a"], c["y"]] - 1).max()
    far += d > 1e-4
print(f"simulation: 60 networks, not at the equilibrium after t = 3000: {far}")
