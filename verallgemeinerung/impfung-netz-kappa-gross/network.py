"""V' <= 0 on whole networks in the original rates (births included), all cities with kappa > gamma, delta > 0,
nu < kappa and delta(kappa-nu) > (gamma-nu)(alpha+kappa-nu), and simulations.

V' is computed from the gradient of V and the model, not from the proof.  Usage: network.py SEED
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

np.seterr(all="ignore")


def rates(rng, n, L):
    """rates of n cities inside the region of the theorem, by rejection"""
    out = []
    while len(out) < n:
        al, ga, de = np.exp(rng.uniform(-L, L, 3))
        ka = ga * (1 + np.exp(rng.uniform(-L, L)))
        G = (al + ka) * ga / (al + ga)
        nu = rng.choice([0, G, G * rng.random(), G + (ka - G) * rng.random(), ka * (1 - np.exp(-rng.uniform(0, L)))], p=[0.05, 0.05, 0.3, 0.4, 0.2])
        if de * (ka - nu) > (1 + 1e-6) * (ga - nu) * (al + ka - nu):
            out.append((al, ga, de, ka, nu, G))
    return np.array(out).T


def network(rng, n, L):
    """rates, contact matrices, endemic equilibrium with given x*"""
    al, ga, de, ka, nu, G = rates(rng, n, L)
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
    c = dict(n=n, al=al, ka=ka, ga=ga, de=de, nu=nu, G=G, A=A, r=r, x=x, a=a, y=y, J=J, W=W)
    c.update(storage(c))
    return c


def storage(c):
    """constants of the storage function, section 4 of SATZ.md, units Gamma = 1, a* + y* = 1"""
    ka, de, nu, m = c["ka"] / c["G"], c["de"] / c["G"], c["nu"] / c["G"], (c["al"] + c["ga"]) / c["G"]
    H, P = (nu + de) / (1 + de), 1 / c["x"] - 1
    l = 1 / (H * P)
    b, Del = 1 + nu * l, ka - nu
    c0, th = (ka - 1) / (Del * l), nu * l / b
    lo, hi = np.zeros(c["n"]), m / (de * Del)

    def at(eta):
        E0 = nu + de - (1 - nu) * eta * de
        return l * (m - eta * de * Del) * de * Del / (m * b * E0), b * ((ka + de) / (de * Del * l) + c0 * eta), E0

    for _ in range(100):
        mid = (lo + hi) / 2
        g, be, _E = at(mid)
        big = np.where(be >= 1, g * be, g * (1 + th * be) / (1 + th)) > 1
        lo, hi = np.where(big, mid, lo), np.where(big, hi, mid)
    g, be, E0 = at(lo)
    return dict(l=l, b=b, eta=lo, beta=be, c0=c0, k1=b * b / (de * Del * l), k2=(1 + th * be) * de * Del / (m * E0), dd=de, th=th)


def weights(c):
    """c_i with sum over the stages of city j of beta equal to c_j J_j*, and the stage weights v_a, v_y"""
    b = c["x"][:, None] * c["W"] * np.r_[c["a"], c["y"]]
    n = c["n"]
    M = (b[:, :n] + b[:, n:]) / c["J"][:, None]     # row sums 1
    w, vec = np.linalg.eig(M.T)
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
    I = c["a"] + c["y"]
    b, de = c["b"], c["dd"]
    Q = -((x - c["x"]) + (a - c["a"]) + (y - c["y"])) / I
    dQ = -(dx + da + dy) / I
    zeta, dzeta = 1 + de * Q / b, de * dQ / b
    d, q = 1 + c["beta"], np.maximum(1, c["beta"])
    M = d - c["c0"] * (v - 1 - c["eta"] * de * Q)
    dZ = dy / c["y"] - c["eta"] * de * dQ
    chi2 = np.where(zeta >= 1, 1 / zeta, (1 - 0.5 * np.log(zeta)) ** 2)
    dS1 = c["k1"] * (c["th"] * (1 - 1 / zeta) + (1 - c["th"]) * (1 - chi2)) / q * dzeta
    dS2 = c["k2"] * (d / M - 1) * dZ
    if change == "without 1 + theta beta":
        dS2 = dS2 / (1 + c["th"] * c["beta"])
    if change == "without S1":
        dS1 = 0 * dS1
    if change == "without S2":
        dS2 = 0 * dS2
    parts += [B * dS1 / c["G"], B * dS2 / c["G"]]
    return sum(p.sum() for p in parts), sum(np.abs(p).sum() for p in parts), (zeta > 0).all(), (M - s).min()


seed = int(sys.argv[1])
rng = np.random.default_rng(seed)
for change in (None, "without S1", "without S2", "without 1 + theta beta"):
    tested = bad = nets = 0
    worst, gap = 1, 9
    for k in range(400):
        c = network(rng, rng.integers(1, 5), rng.choice([1.5, 4]))
        w = weights(c)
        hit = False
        for j in range(150):
            sc = rng.choice([0.03, 0.3, 1, 3])
            X = np.array([c["x"], c["a"], c["y"]]) * np.exp(sc * rng.normal(size=(3, c["n"])))
            X[0] = np.minimum(X[0], 1)
            f, scale, inside, g = vdot(c, w, X, change)
            if inside:
                tested += 1
                gap = min(gap, g)
                worst = min(worst, -f / scale)
                hit |= f > 1e-9 * scale
        nets += hit
    print(f"V' on 400 networks {change or 'as in SATZ.md':24s} states {tested}  networks with V' > 0: {nets}  min -V'/scale {worst:.1e}  min(M - s) {gap:.1e}", flush=True)
far = 0
for k in range(60):
    c = network(rng, rng.integers(1, 5), 1.5)
    n = c["n"]
    N0 = rng.dirichlet(np.ones(3), n).T * rng.random(n)
    sol = solve_ivp(lambda t, X: field(c, X.reshape(3, n)).ravel(), (0, 3000), N0.ravel(), method="LSODA", rtol=1e-9, atol=1e-13)
    dist = np.abs(sol.y[:, -1] / np.r_[c["x"], c["a"], c["y"]] - 1).max()
    far += dist > 1e-4
print(f"simulation: 60 networks, not at the equilibrium after t = 3000: {far}")
