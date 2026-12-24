"""The whole theorem on random networks (floating point, a hint and not a proof).  Usage: network.py SEED

1. Cities with (A), (B), (C), (D) or closed, mixed, vaccinated newborn in most of them: does every start end where the
   theorem says?  Starts include z = 0, which is below the stock of people vaccinated at birth.
2. Arbitrary rates, no condition: the growth estimate (5) of section 5.4 and the formula (3) of section 5.3, at random states.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

np.seterr(divide="ignore", invalid="ignore")       # closed cities use their own formulas
rng = np.random.default_rng(int(sys.argv[1]))


def city(kind):
    r = lambda s=1.0: float(np.exp(rng.normal(0, s)))
    on = lambda q: float(rng.random() < q)
    while True:
        c = dict(al=r(), ka=r() * on(.8), ga=r(), de=r(), nu=r() * on(.6), mu=.3 * r(), p=rng.random() * on(.85), dA=r() * on(.7), dY=r() * on(.6), dZ=r() * on(.5))
        if rng.random() < .1:
            c["p"] = 1.0
        I1 = c["ka"] * (c["al"] + c["ka"] + c["dA"]) <= c["ka"] * (c["ga"] + c["dY"]) + c["al"] * c["ga"]
        I2 = c["ka"] * c["de"] <= c["ka"] * (c["ga"] + c["dY"]) + c["al"] * c["ga"]
        if kind == "free":
            return c
        if kind == "A":
            c.update(dA=0, dY=0, dZ=0)
            return c
        if kind == "closed":
            c.update(dA=0, dY=0, dZ=0, mu=0)
            return c
        if kind == "C" and c["p"] < 1:
            c.update(de=0)
            return c
        half = c["nu"] == 0 or c["dZ"] == 0
        if kind == "B" and half and I1:
            return c
        if kind == "D" and not I1 and (c["nu"] == 0 or (c["dZ"] == 0 and I2)):
            return c


def network(kinds):
    n = len(kinds)
    cs = [city(k) for k in kinds]
    P = {k: np.array([c[k] for c in cs]) for k in cs[0]}
    WA = np.exp(rng.normal(0, 1, (n, n))) * (rng.random((n, n)) < .6)
    WI = np.exp(rng.normal(0, 1, (n, n))) * (rng.random((n, n)) < .6)
    for i in range(n):
        WA[(i + 1) % n, i] += .3                        # a ring, so the network is irreducible
    P["r"], P["rho"], P["e0"] = P["al"] + P["ka"] + P["mu"] + P["dA"], P["ga"] + P["mu"] + P["dY"], P["de"] + P["mu"] + P["dZ"]
    open_ = P["mu"] * (P["e0"] - P["p"] * (P["mu"] + P["dZ"])), P["mu"] * P["e0"] + P["nu"] * (P["mu"] + P["dZ"])
    P["x0"] = np.where(P["mu"] == 0, P["de"] / (P["de"] + P["nu"]), open_[0] / np.where(P["mu"] == 0, 1, open_[1]))
    P["z0"] = (P["mu"] * P["p"] + P["nu"] * P["x0"]) / P["e0"]
    return P, WA, WI


def kmat(P, WA, WI, lam=0.0, c=1.0):
    return c * P["x0"][:, None] * (WA / (P["r"] + lam) + WI * P["al"] / ((P["r"] + lam) * (P["rho"] + lam)))


rad = lambda K: abs(np.linalg.eigvals(K)).max()


def field(P, WA, WI, n):
    def F(_, u):
        x, a, y, z = u.reshape(4, n)
        J = x * (WA @ a + WI @ y)
        return np.r_[P["mu"] * (1 - P["p"]) - (P["mu"] + P["nu"]) * x + P["de"] * z - J, J - P["r"] * a, P["al"] * a - P["rho"] * y,
                     P["mu"] * P["p"] + P["ka"] * a + P["ga"] * y + P["nu"] * x - P["e0"] * z]
    return F


def equilibrium(P, WA, WI):
    """fixed point of the infection pressure f, independent of the simulation"""
    G0 = np.where(P["mu"] == 0, (P["r"] + P["de"] + P["de"] * P["al"] / P["rho"]) / (P["r"] * (P["de"] + P["nu"])), 0.)
    Dl = (P["mu"] + P["nu"]) * P["e0"] - P["de"] * P["nu"]
    open_ = (P["e0"] - P["de"] * (P["ka"] + P["ga"] * P["al"] / P["rho"]) / P["r"]) / np.where(P["mu"] == 0, 1, Dl)
    G0 = np.where(P["mu"] == 0, G0, open_)
    f = np.ones(len(G0))
    for _ in range(200000):
        J = P["x0"] * f / (1 + G0 * f)
        a = J / P["r"]
        g = WA @ a + WI @ (P["al"] * a / P["rho"])
        if abs(g / f - 1).max() < 1e-14:
            break
        f = g
    J = P["x0"] * f / (1 + G0 * f)
    a = J / P["r"]
    y = P["al"] * a / P["rho"]
    x = P["x0"] - G0 * J
    return np.r_[x, a, y, (P["mu"] * P["p"] + P["ka"] * a + P["ga"] * y + P["nu"] * x) / P["e0"]], G0


# --- part 1
res = {}
for t in range(120):
    n = int(rng.integers(1, 5))
    kinds = list(rng.choice(["A", "B", "C", "D", "D", "closed"], n))
    if t % 2:
        kinds[0] = "D"
    P, WA, WI = network(kinds)
    R = rad(kmat(P, WA, WI))
    target = float(rng.choice([.5, .8, 1.3, 2, 5]))
    WA, WI = WA * target / R, WI * target / R
    eq, G0 = equilibrium(P, WA, WI) if target > 1 else (np.r_[P["x0"], 0 * P["x0"], 0 * P["x0"], P["z0"]], None)
    T = 60 / min([1] + [m for m in P["mu"] if m > 0] + [d for d in P["de"] if d > 0]) / min(1, abs(target - 1))
    far = 0.
    for s in range(3):
        u = rng.dirichlet([.5] * 4, n).T * np.where(P["mu"] == 0, 1, rng.uniform(.3, 2))
        if s:
            u[0] += np.where(P["mu"] == 0, u[3], 0)
            u[3] = 0
        so = solve_ivp(field(P, WA, WI, n), (0, T), u.ravel(), method="LSODA", rtol=1e-9, atol=1e-13)
        far = max(far, abs(so.y[:, -1] - eq).max() if so.success else np.inf)
    key = ("with a (D) city and p > 0, " if any(k == "D" and q > 0 for k, q in zip(kinds, P["p"])) else "other networks, ") + ("R0 > 1" if target > 1 else "R0 < 1")
    c = res.setdefault(key, [0, 0, 0.])
    c[0] += 1
    c[1] += not far <= 1e-5
    c[2] = max(c[2], far)
for k in sorted(res):
    print(f"1. {k}: {res[k][0]} networks, {res[k][1]} with a start that ends elsewhere, largest distance {res[k][2]:.1e}")

# --- part 2
N = 4000
bad = dict(growth=0, control=0, bound=0)
for t in range(N):
    n = int(rng.integers(1, 5))
    P, WA, WI = network([str(k) for k in rng.choice(["free", "free", "closed"], n)])
    P["p"] = np.where(P["de"] + P["mu"] * (1 - P["p"]) > 0, P["p"], 0)
    R = rad(kmat(P, WA, WI))
    target = float(np.exp(rng.uniform(.05, 2)))
    WA, WI = WA * target / R, WI * target / R
    eps = .5 * (1 - 1 / target)
    lam = brentq(lambda q: rad(kmat(P, WA, WI, q, 1 - eps)) - 1, 0, 1e4)
    w, V = np.linalg.eig(kmat(P, WA, WI, lam, 1 - eps).T)
    u = abs(V[:, np.argmax(w.real)].real)
    tY = (u * (1 - eps) * P["x0"]) @ WI / (P["rho"] + lam)
    x = P["x0"] * (1 - eps + rng.random(n) * eps * rng.choice([0, 1, 3]))
    a, y = np.exp(rng.normal(0, 3, n)) * (rng.random(n) < .8), np.exp(rng.normal(0, 3, n)) * (rng.random(n) < .8)
    d = field(P, WA, WI, n)(0, np.r_[x, a, y, P["z0"]]).reshape(4, n)
    L, dL = u @ a + tY @ y, u @ d[1] + tY @ d[2]
    bad["growth"] += dL < lam * L - 1e-9 * (abs(dL) + (P["r"] * u) @ a + (P["rho"] * tY) @ y + 1e-300) * 10
    bad["control"] += dL < 1.05 * lam * L - 1e-9 * abs(dL)
    # R0 <= 1: L' = sum u_i F_i (R0 x_i - x0_i)
    q = rng.uniform(.3, 1) / target
    WA, WI = WA * q, WI * q
    K = kmat(P, WA, WI)
    w, V = np.linalg.eig(K.T)
    R1, u = w.real.max(), abs(V[:, np.argmax(w.real)].real)
    tY, tA = (u * P["x0"]) @ WI / P["rho"], R1 * u
    x = P["x0"] * rng.uniform(0, 2, n)
    d = field(P, WA, WI, n)(0, np.r_[x, a, y, P["z0"]]).reshape(4, n)
    Fp = WA @ a + WI @ y
    bad["bound"] += abs(tA @ d[1] + tY @ d[2] - (u * Fp) @ (R1 * x - P["x0"])) > 1e-8 * ((tA * P["r"]) @ a + (tY * P["rho"]) @ y + (u * Fp) @ (x + P["x0"]) + 1e-300)
print(f"2. {N} networks with arbitrary rates: L' >= lam L violated {bad['growth']}, L' = sum u F (R0 x - x0) violated {bad['bound']}")
print(f"   control, growth rate 5 % too large: violated {bad['control']} (must be > 0)")
