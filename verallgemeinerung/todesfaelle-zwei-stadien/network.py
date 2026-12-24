"""Networks. eig: Jacobian at the equilibrium from finite differences of the model itself, for constant
immigration with mass action (I) and with contacts by share, J_i = x_i sum_j W_ij a_j / N_j (C), and births b N with
shares (B). sim: simulated networks, distance to the equilibrium at the end. Rates over many orders of magnitude,
hence stiff solver."""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

from model import KEYS, random_city


def make(rng, n, order=True, spread=3.0):
    cs = [random_city(rng, spread) for _ in range(n)]
    p = {k: np.array([c[k] for c in cs]) for k in KEYS}
    if not order:  # any death rates of the four groups
        for k in ["da", "dy", "eta"]:
            p[k] = np.exp(rng.uniform(-spread, spread, n)) - p["mu"]
    W = np.exp(rng.uniform(-3, 3, (2, n, n)))
    if rng.random() < 0.3:
        W[rng.integers(2)] = 0
    if n > 1 and rng.random() < 0.6:  # one-way ring
        ring = np.roll(np.eye(n), 1, axis=0) + 1e-3 * np.eye(n)
        W = W * ring
    p["WA"], p["WI"] = W
    p["L"] = np.exp(rng.uniform(-1, 1, n)) * p["mu"]
    return p


def field(p, kind):
    n = len(p["mu"])

    def f(t, u):
        x, a, y, z = u.reshape(4, n)
        if kind == "B":  # stay on the set of shares, which repels rounding errors when the population shrinks
            x, a, y, z = u.reshape(4, n) / u.reshape(4, n).sum(0)
        N = x + a + y + z
        q = N if kind == "C" else 1.0
        J = x * (p["WA"] @ (a / q) + p["WI"] @ (y / q))
        birth = p["b"] * N if kind == "B" else p["L"]
        d = np.array([birth - (p["mu"] + p["nu"]) * x + p["dl"] * z - J,
                      J - (p["al"] + p["ka"] + p["mu"] + p["da"]) * a,
                      p["al"] * a - (p["ga"] + p["mu"] + p["dy"]) * y,
                      p["ka"] * a + p["ga"] * y + p["nu"] * x - (p["dl"] + p["mu"] + p["eta"]) * z])
        if kind == "B":  # shares, sum 1
            d -= np.array([x, a, y, z]) * d.sum(0)
        return d.ravel()

    return f


def scale(p, R0, kind):
    """rescale W so that the threshold number is R0"""
    r, rho = p["al"] + p["ka"] + p["mu"] + p["da"], p["ga"] + p["mu"] + p["dy"]
    e = p["dl"] + p["mu"] + p["eta"]
    X = p["L"] / (p["mu"] + p["nu"] - p["dl"] * p["nu"] / e)
    if kind == "B":
        r, rho, e = r - p["mu"] + p["b"], rho - p["mu"] + p["b"], e - p["mu"] + p["b"]
        X = e / (e + p["nu"])
    N0 = X * (1 + p["nu"] / e) if kind == "C" else 1.0
    K = X[:, None] * (p["WA"] / (r * N0) + p["WI"] * p["al"] / (r * rho * N0))
    k = R0 / max(abs(np.linalg.eigvals(K)))
    p["WA"], p["WI"] = p["WA"] * k, p["WI"] * k


def equilibrium(p, kind):
    """fixed point iteration in the force of infection: for given force the city state is linear (Perron for B)"""
    n = len(p["mu"])
    r, rho = p["al"] + p["ka"] + p["mu"] + p["da"], p["ga"] + p["mu"] + p["dy"]
    e = p["dl"] + p["mu"] + p["eta"]
    lf = np.zeros(n)

    def state(f):
        out = np.empty((4, n))
        for i in range(n):
            A = np.array([[-p["mu"][i] - p["nu"][i] - f[i], 0, 0, p["dl"][i]], [f[i], -r[i], 0, 0],
                          [0, p["al"][i], -rho[i], 0], [p["nu"][i], p["ka"][i], p["ga"][i], -e[i]]])
            if kind == "B":
                A[0] += p["b"][i]
                v, V = np.linalg.eig(A)
                q = V[:, np.argmax(v.real)].real
                out[:, i] = q / q.sum()
            else:
                out[:, i] = np.linalg.solve(A, [-p["L"][i], 0, 0, 0])
        return out

    def force(s):
        q = s.sum(0) if kind == "C" else 1.0
        return p["WA"] @ (s[1] / q) + p["WI"] @ (s[2] / q)

    for _ in range(3000):
        new = np.log(force(state(np.exp(lf))))
        if abs(new - lf).max() < 1e-13:
            break
        lf = new
    lf, info, ok, _ = fsolve(lambda g: np.log(force(state(np.exp(g)))) - g, lf, full_output=True, xtol=1e-13)
    return state(np.exp(lf)).ravel(), abs(info["fvec"]).max()


def jac(f, u):
    J = np.empty((len(u), len(u)))
    for k in range(len(u)):
        h = 1e-5 * max(abs(u[k]), 1e-9)
        d = np.zeros(len(u))
        d[k] = h
        J[:, k] = (f(0, u + d) - f(0, u - d)) / (2 * h)
    return J


def one(args):
    mode, kind, order, seed = args
    rng = np.random.default_rng([seed, ord(kind), order, mode == "sim"])
    n = int(rng.integers(1, 7))
    p = make(rng, n, order, 3.0 if mode == "eig" else 2.0)
    p["b"] = np.exp(rng.uniform(-3, 3, n))
    scale(p, 1 + float(np.exp(rng.uniform(-2, 4))), kind)
    try:
        u, res = equilibrium(p, kind)
    except np.linalg.LinAlgError:
        return None
    if res > 1e-8 or u.min() <= 0 and p["nu"].min() > 0:
        return None
    f = field(p, kind)
    if mode == "eig":
        v = np.linalg.eigvals(jac(f, u))
        if kind == "B":  # n directions leave the set of shares with sum 1
            P = np.kron(np.ones(4), np.eye(n))
            M = jac(f, u)
            S = np.linalg.svd(P)[2][n:]
            v = np.linalg.eigvals(S @ M @ S.T)
        k = np.argmax(v.real / (abs(v) + 1e-300))
        return float(v[k].real / abs(v[k])), abs(v).max() / abs(v[k]), seed
    s = np.exp(rng.uniform(-8, 2, 4 * n)) * u
    if kind == "B":
        s = (s.reshape(4, n) / s.reshape(4, n).sum(0)).ravel()
    v = np.linalg.eigvals(jac(f, u)).real
    if kind == "B":
        S = np.linalg.svd(np.kron(np.ones(4), np.eye(n)))[2][n:]
        v = np.linalg.eigvals(S @ jac(f, u) @ S.T).real
    T, calls = 60 / abs(v).min(), [0]

    def g(t, q):
        calls[0] += 1
        if calls[0] > 300000:
            raise TimeoutError
        return f(t, q)

    try:
        q = solve_ivp(g, (0, T), s, method="LSODA", rtol=1e-8, atol=1e-13 * u.max(), t_eval=[T])
    except TimeoutError:
        return np.inf, n, seed
    return (float(abs(q.y[:, -1] / u - 1).max()) if q.success else np.inf), n, seed


if __name__ == "__main__":
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    with Pool() as pool:
        for kind in "ICB":
            for order in (True, False):
                R = [q for q in pool.map(one, [("eig", kind, order, i) for i in range(m)], chunksize=8) if q]
                k = max(R)
                print(f"eig {kind} {'dl, dy >= 0' if order else 'any death rates'}: networks {len(R)} of {m}, "
                      f"largest Re/|.| of an eigenvalue {k[0]:.2e} (stiffness there {k[1]:.1e}), positive "
                      f"{sum(q[0] > 1e-6 for q in R)}", flush=True)
        for kind in "ICB":
            R = [q for q in pool.map(one, [("sim", kind, True, i) for i in range(m // 5)], chunksize=2) if q]
            d = np.array([q[0] for q in R])
            print(f"sim {kind}: networks {len(R)}, not within 1e-3 of the equilibrium {(d > 1e-3).sum()}, "
                  f"of these not finished {np.isinf(d).sum()}, seeds {[q[2] for q in R if q[0] > 1e-3][:8]}", flush=True)
