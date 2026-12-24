"""V' <= 0 on whole networks in the original rates, and simulations.  Usage: network.py SEED [noU]

Each city satisfies (B) or has lifelong immunity (delta = 0, any rates).  The simulations also contain
cities without disease deaths and with arbitrary rates (case (A), whose storage function is not coded here).
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
import storage as st

np.seterr(all="ignore")


def network(rng, n, L, with_A=False):
    ex = lambda: np.exp(rng.uniform(-L, L, n))
    while True:
        c = dict(al=ex(), ga=ex(), de=ex(), mu=ex() * np.exp(-rng.uniform(0, L, n)))
        c["ka"] = np.where(rng.random(n) < .5, ex(), c["ga"] * rng.random(n)) * (rng.random(n) > .15)
        c["da"], c["dy"] = ex() * (rng.random(n) > .3), ex() * (rng.random(n) > .2)
        vacc = rng.random(n) < .6
        c["nu"], c["eta"] = np.where(vacc, ex(), 0), np.where(vacc, 0, ex() * (rng.random(n) > .4))
        life = rng.random(n) < .2
        c["de"] = np.where(life, 0, c["de"])
        A = (rng.random(n) < .3) & ~life if with_A else np.zeros(n, bool)
        for k in ("da", "dy", "eta"):
            c[k] = np.where(A, 0, c[k])
        dead = c["da"] + c["dy"] + c["eta"] > 0
        if not (life | A | (st.admissible(c) & dead)).all():
            continue
        c["J"] = ex()
        a = c["J"] / (c["al"] + c["ka"] + c["mu"] + c["da"])
        y = c["al"] * a / (c["ga"] + c["mu"] + c["dy"])
        e = c["de"] + c["mu"] + c["eta"]
        x = (a + y) * np.exp(rng.uniform(-L, 1.5 * L, n))
        c["Lam"] = c["J"] + (c["mu"] + c["nu"]) * x - c["de"] * (c["ka"] * a + c["ga"] * y + c["nu"] * x) / e
        if (c["Lam"] > 0).all():
            break
    c["life"] = life
    p = st.reduce_city(c)
    p["n_c"] = n
    for k in ("l", "n", "zs", "psi", "Ss", "unit", "Gam", "r", "g"):      # not used for delta = 0
        p[k] = np.where(life, 1.0, p[k])
    p["psi"] = np.where(life, 0.5, p["psi"])
    W = np.exp(rng.uniform(-3, 3, (n, 2 * n)))
    which = rng.random()
    if which < .25:
        W[:, n:] = 0
    elif which > .8:
        W[:, :n] = 0
    p["W"] = W * (p["J"] / p["x"] / (W @ np.r_[p["a"], p["y"]]))[:, None]
    return p


def weights(p):
    n = p["n_c"]
    f = p["x"][:, None] * p["W"] * np.r_[p["a"], p["y"]]
    M = (f[:, :n] + f[:, n:]) / p["J"][:, None]
    w, vec = np.linalg.eig(M.T)
    v = np.abs(np.real(vec[:, np.argmax(np.real(w))]))
    ci = v / p["J"]
    return ci, v, ci @ f[:, n:]


def field(p, X):
    x, a, y, z = X
    J = x * (p["W"] @ np.r_[a, y])
    return np.array([p["Lam"] - (p["mu"] + p["nu"]) * x + p["de"] * z - J, J - p["r0"] * a,
                     p["al"] * a - p["ry"] * y, p["ka"] * a + p["ga"] * y + p["nu"] * x - p["ez"] * z])


def vdot(p, wt, X, noU=False):
    ci, B, Qy = wt
    x, a, y, z = X
    dx, da, dy, dz = field(p, X)
    s, e, v = x / p["x"], a / p["a"], y / p["y"]
    parts = [ci * (1 - 1 / s) * dx, B / p["J"] * (1 - 1 / e) * da, Qy / (p["ry"] * p["y"]) * (1 - 1 / v) * dy]
    if not noU:
        T = e / v - 1
        u, live = p["unit"], ~p["life"]
        S = (p["pa"] * x + p["pa"] * a + p["py"] * y + p["ret"] * z) / u
        dS = (p["pa"] * (dx + da) + p["py"] * dy + p["ret"] * dz) / u / p["Gam"]
        ze, dzr = z / p["z"], p["ret"] * dz / u / p["Gam"]
        A, _ = st.best_scale(S, p["zs"] * ze, p)
        g = st.slope(A * ze, p["l"], p["n"])
        dL = st.reserve_weight(T, p) / p["r"] * (da / a - dy / y) / p["Gam"]
        parts += [np.where(live, B * p["pa"] * q, 0) for q in ((1 - A) / p["psi"] * dS, A * g * dzr, dL)]
    return sum(q.sum() for q in parts), sum(abs(q).sum() for q in parts)


def main(seed, noU=False):
    rng = np.random.default_rng(seed)
    nets = rng_bad = states = 0
    worst = -np.inf
    for _ in range(500):
        p = network(rng, rng.integers(1, 5), rng.choice([1.0, 2.5, 4.0]))
        if not (np.isfinite(p["l"]).all() and (p["x"] > 0).all()):
            continue
        wt = weights(p)
        nets += 1
        top = -np.inf
        for _ in range(60):
            size = np.exp(-rng.uniform(-1, 6))
            X = np.array([p["x"], p["a"], p["y"], p["z"]]) * np.exp(size * rng.normal(0, 1, (4, p["n_c"])))
            d, sc = vdot(p, wt, X, noU)
            top = max(top, d / sc)
            states += 1
        rng_bad += top > 1e-9
        worst = max(worst, top)
    print(f"seed {seed} {'without U (control)' if noU else 'V'}: {nets} networks, {states} states, networks with V' > 0: {rng_bad}, largest V'/size {worst:.1e}")
    if noU:
        return
    done = far = 0
    dist = []
    for _ in range(60):
        n = rng.integers(1, 5)
        p = network(rng, n, 1.5, with_A=True)
        if not (p["x"] > 0).all():
            continue
        X0 = np.array([p["x"], p["a"], p["y"], p["z"]]) * np.exp(rng.normal(0, 1.5, (4, n)))
        slowest = min(p["mu"].min(), p["r0"].min(), p["ry"].min())
        eq = np.r_[p["x"], p["a"], p["y"], p["z"]]
        sol = solve_ivp(lambda t, X: field(p, X.reshape(4, n)).ravel(), (0, 60 / slowest), X0.ravel(), method="LSODA", rtol=1e-8, atol=1e-12 * eq)
        d = np.max(abs(sol.y[:, -1] / eq - 1))
        dist.append(d)
        done += 1
        far += d > 1e-3
    print(f"  simulations (also with cities of case (A)): {done}, not at the equilibrium at the end: {far}, largest relative distance {max(dist):.1e}")


if __name__ == "__main__":
    main(int(sys.argv[1]), len(sys.argv) > 2)
