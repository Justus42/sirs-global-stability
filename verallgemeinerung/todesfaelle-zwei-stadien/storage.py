"""Large disturbances, one city under any periodic pressure from outside.

phi = force of infection / its equilibrium value, e = a/a*, h(q) = q - 1 - ln q. The proofs in this repository need
for each city a function U with U' <= J*(h(phi) - h(e)). Such a function can only exist if
     C = mean of h(phi) - mean of h(e) >= 0     for every periodic phi.                                   (*)
Here C is minimized over phi (n values per period, gradient) for many cities. C < 0 rules the method out for that
city. C >= 0 in all runs is only a hint. Infection by the second stage needs less, since h(y/y*) has a smaller mean.
"""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize

from model import city_G, derived, random_city


def h(q):
    return q - 1 - np.log(q)


class City:
    def __init__(self, c, F, T, n=256):
        # implicit Euler steps: keeps all states positive and Jensen's inequality, so under-resolved inputs do not
        # produce false violations as easily as with the exact frequencies
        lam = (1 - np.exp(-2j * np.pi * np.fft.rfftfreq(n))) * n / T
        self.n, self.F, self.c, self.T = n, F, c, T
        self.G = city_G(c, lam)
        self.E = 1 / (1 + lam / derived(c)[0])
        self.s0 = 1 + F * self.G[0].real

    def conv(self, K, u):
        return np.fft.irfft(K * np.fft.rfft(u), self.n)

    def states(self, j):
        return self.s0 - self.F * self.conv(self.G, j), self.conv(self.E, j)

    def cost(self, u):
        j = np.exp(np.clip(u, -40, 40))
        s, e = self.states(j)
        if s.min() <= 1e-9 or e.min() <= 1e-300:
            return 1e6, np.zeros_like(u)
        C = np.mean(j / s - np.log(j) + np.log(s) - e + np.log(e))
        ds = -j / s**2 + 1 / s
        dj = 1 / s - 1 / j - 1 + self.conv(np.conj(self.E), 1 / e) - self.F * self.conv(np.conj(self.G), ds)
        return C, dj * j / self.n

    def start(self, phi):
        """ln j for the periodic solution under a given phi (linear equations for x, a, y, z; implicit Euler)"""
        c, dt = self.c, self.T / self.n
        r, rho, e = derived(c)
        f = self.F * phi
        A = np.zeros((self.n, 4, 4))
        A[:, 0, 0], A[:, 0, 3] = -c["mu"] - c["nu"] - f, c["dl"]
        A[:, 1, 0], A[:, 1, 1] = f, -r
        A[:, 2, 1], A[:, 2, 2] = c["al"], -rho
        A[:, 3] = [c["nu"], c["ka"], c["ga"], -e]
        # equilibrium with x = 1
        aa = self.F / r
        y = c["al"] * aa / rho
        z = (c["nu"] + c["ka"] * aa + c["ga"] * y) / e
        b = np.array([c["mu"] + c["nu"] + self.F - c["dl"] * z, 0, 0, 0])
        I = np.eye(4)
        P = np.linalg.inv(I - dt * A)
        q = dt * (P @ b)
        M, v = I, np.zeros(4)
        for k in range(self.n):
            M, v = P[k] @ M, P[k] @ v + q[k]
        w, x = np.linalg.solve(I - M, v), np.empty(self.n)
        for k in range(self.n):
            w = P[k] @ w + q[k]
            x[k] = w[0]
        return np.log(np.maximum(phi * x, 1e-300))


def amplitude(c, F, T, u):
    m = City(c, F, T)
    s, e = m.states(np.exp(u))
    return float(np.ptp(np.log(np.maximum(e, 1e-300))))


def search(c, F, T, rng, tries=3):
    m, best = City(c, F, T), (np.inf, None)
    for _ in range(tries):
        depth, duty = np.exp(-rng.uniform(1, 9)), rng.uniform(0.05, 0.95)
        t = np.arange(m.n) / m.n
        phi = np.where(t < duty, 1.0, depth) * np.exp(rng.uniform(-1, 1.5))
        u = m.start(phi)
        if not np.isfinite(m.cost(u)[0]) or m.cost(u)[0] >= 1e6:
            # small input always admissible
            u = np.log(np.where(t < duty, 1.0, depth) * 0.9 * min(1, m.s0 / (F * abs(m.G).max() + 1e-12)))
        r = minimize(m.cost, u, jac=True, method="L-BFGS-B", options={"maxiter": 300})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    return best


def one(args):
    kind, seed = args
    rng = np.random.default_rng([seed, len(kind)])
    if kind == "deaths":
        c = random_city(rng, spread=3.5)
    elif kind == "none":
        c = random_city(rng, spread=3.5, death=False)
    elif kind == "immune":
        c = random_city(rng, spread=3.5)
        c["eta"] = float(np.exp(rng.uniform(-4, 4)))
    else:
        c = random_city(rng, spread=3.5, death=False)
        c["mu"] = float(np.exp(rng.uniform(-6, -1)))
        c["da"] = c["dy"] = c["eta"] = -0.999 * c["mu"]
    r, rho, e = derived(c)
    F = float(np.exp(rng.uniform(-4, 4))) / city_G(c, 0j).real
    slow = 1 / min(c["mu"] + c["nu"], e, r, rho)
    T = float(np.exp(rng.uniform(np.log(1 / max(r, e)), np.log(10 * slow))))
    C, u = search(c, F, T, rng)
    return C, c, F, T, (amplitude(c, F, T, u) if u is not None else 0)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    # control with a known violation (ohne-ordnung/SATZ.md, section 6): susceptible people die 1000 times faster
    c = dict(mu=0.01, nu=0, dl=1, al=1e-7, ka=1, ga=1, da=-0.00999, dy=-0.00999, eta=-0.00999)
    F = 4 / city_G(c, 0j).real
    m = City(c, F, 60.0, 2048)
    t = np.arange(2048) / 2048 * 60
    phi = np.where(t < 50, 1.0, 0.001)
    u = m.start(phi)
    s, e = m.states(np.exp(u))
    print("known example: residual", np.abs(np.exp(u) / s - phi).max().round(4), "mean h(phi)", h(phi).mean().round(3),
          "mean h(e)", h(e).mean().round(3), "(expected 0.98 and 2.36)")
    with Pool() as p:
        for kind in ["none", "deaths", "immune", "control"]:
            res = p.map(one, [(kind, i) for i in range(n)], chunksize=8)
            C = np.array([q[0] for q in res])
            amp = np.array([q[4] for q in res])
            k = int(np.argmin(C))
            print(f"{kind}: cities {n}, C < -1e-6 in {(C < -1e-6).sum()}, smallest C {C[k]:.3e}, "
                  f"ended at the equilibrium (amplitude < 1e-2) in {(amp < 1e-2).sum()}")
            if C[k] < -1e-6:
                print("   ", {a: float(f'{b:.4g}') for a, b in res[k][1].items()}, "F %.4g T %.4g" % res[k][2:4],
                      "amplitude %.3g" % res[k][4])
