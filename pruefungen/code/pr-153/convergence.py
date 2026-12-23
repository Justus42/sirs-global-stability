"""Networks inside the theorem, simulated in logarithms until they are at rest: 1 to 5 cities with their own time scales, slow or no
vaccination, (d) often exactly on its boundary, mixed with rows (a), (b) of [N].  Extreme starts.  Also eigenvalues at the equilibrium.
Positive control: known unstable chain with three stages.  Usage: convergence.py SEED SECONDS [extended]
extended: at least one city with (e) of section 8a that violates (d)"""
import sys
import time

import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(int(sys.argv[1]))
EXT = "extended" in sys.argv


def city(kind):
    while True:
        al, ga = np.exp(rng.uniform(-2.5, 2.5, 2))
        mu = rng.choice([0, rng.random() * .1])
        ka = ga * (rng.choice([0, 1, rng.random()]) if kind != "a" else 1 + rng.exponential(1))
        G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
        nu = G * rng.choice([0, 1e-2, rng.random(), 1 + rng.exponential(2)])
        nu = max(0, nu - mu)
        de = G * np.exp(rng.uniform(-3.5, 1.5))
        if kind == "d":
            top = 5 * G if ka >= ga else min(5 * G, G * min(al + ka + mu, ga + mu) / (ga - ka))
            if nu + mu > G:
                top = min(top, G)
            de = top * rng.choice([1, 1, rng.random(), .03])
            ok = True
        elif kind == "a":
            ok = de * (ka - nu) <= G * (nu + mu + de)
        else:
            ok = ka < ga and ka <= nu and ka + de <= al + ga and (5 * de <= 6 * (nu + mu) or (de <= 2 * (nu + mu) and 50 * de <= al + ga + mu))
        if ok:
            return np.array([al, ka, ga, de, nu, mu]) * np.exp(rng.uniform(-1, 1))


def city_e():
    """(e) of section 8a holds, (d) does not; returns the rates and P = X/x* - 1"""
    while True:
        q = city("d")
        al, ka, ga, de, nu, mu = q
        r, g = al + ka + mu, ga + mu
        G = r * g / (al + g)
        d, m, P = np.exp(rng.uniform(-2, 4)), (nu + mu) / G, np.exp(rng.uniform(-3, 4))
        La, R, A = d * (ga - ka) / min(r, g), 1 + P, m + d
        if m > 1 or La <= 1:
            continue
        nn = m * (1 + d) / (A * P)
        B, X = (1 + nn) * P / R, La ** 2 * P / ((1 + d) ** 2 * R)
        if X <= 2 - B and La * d / (A * R) <= d * B + np.sqrt((1 + 2 * nn) * (1 - X / 2)):
            q[3] = d * G
            return q, P


def network():
    n = int(rng.integers(1, 6))
    kinds = ["d"] + list(rng.choice(["d", "d", "a", "b"], n - 1))
    if EXT:
        kinds = [k if i and rng.random() < .4 else "e" for i, k in enumerate(kinds)]
    drawn = [city_e() if k == "e" else (city(k), None) for k in kinds]
    al, ka, ga, de, nu, mu = np.array([q[0] for q in drawn]).T
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    G, X = r * g / (al + g), (mu + de) / A
    xs = X / (1 + np.array([P or w for (_, P), w in zip(drawn, np.exp(rng.uniform(-3, 4, n)))]))
    Js = A * (X - xs) / (1 + de / G)
    ring = np.roll(np.eye(n), 1, 1)
    W = [ring if rng.random() < .4 else ring * .1 + rng.exponential(1, (n, n)) * (rng.random((n, n)) < .5) for _ in range(2)]
    m = rng.integers(0, 3)
    WA, WI = W[0] * (m != 0), W[1] * (m != 1)
    as_, ys = Js / r, al * Js / (r * g)
    f = Js / (xs * (WA @ as_ + WI @ ys))
    WA, WI = WA * f[:, None], WI * f[:, None]
    ev = np.linalg.eigvals(np.block([[-np.diag(A + Js / xs), -np.diag(de) - xs[:, None] * WA, -np.diag(de) - xs[:, None] * WI],
                                     [np.diag(Js / xs), xs[:, None] * WA - np.diag(r), xs[:, None] * WI], [np.zeros((n, n)), np.diag(al), -np.diag(g)]]))
    rate = -ev.real.max()

    def rhs(t, w):
        # J/a from differences of logarithms: prevalence may drop below 1e-308 between two waves
        x, la, ly = w[:n], w[n:2 * n], w[2 * n:]
        a, y = np.exp(la), np.exp(ly)
        q = (WA * np.exp(np.minimum(la - la[:, None], 600)) + WI * np.exp(np.minimum(ly - la[:, None], 600))).sum(1)
        return np.r_[mu * (1 - x) - nu * x + de * (1 - x - a - y) - x * (WA @ a + WI @ y), x * q - r, al * np.exp(np.minimum(la - ly, 600)) - g]

    k = rng.integers(0, 4)
    if k == 0:                                                        # one infected person in 10^8, everyone susceptible
        x0, a0, y0 = np.full(n, 1 - 2e-8), np.full(n, 1e-8), np.full(n, 1e-8)
    elif k == 1:                                                      # nobody susceptible, all infected
        t = rng.random(n)
        x0, a0, y0 = np.zeros(n), t * .999 + 1e-6, (1 - t) * .999 + 1e-6
    elif k == 2:                                                      # nearly everyone immune
        x0, a0, y0 = np.full(n, 1e-6), np.full(n, 1e-5), np.full(n, 1e-5)
    else:
        t = rng.dirichlet(np.ones(4), n)
        x0, a0, y0 = t[:, 0], t[:, 1] + 1e-12, t[:, 2] + 1e-12
    w, T = np.r_[x0, np.log(a0), np.log(y0)], 40 / max(rate, 1e-9)
    dist = np.inf
    for _ in range(12):
        for method in ("LSODA", "Radau"):                              # Radau only if LSODA gives up
            sol = solve_ivp(rhs, (0, T), w, method=method, rtol=1e-9, atol=1e-11)
            if sol.success and np.isfinite(sol.y[:, -1]).all():
                break
        else:
            return None
        w = sol.y[:, -1]
        dist = max(np.abs(w[:n] / xs - 1).max(), np.abs(w[n:2 * n] - np.log(as_)).max(), np.abs(w[2 * n:] - np.log(ys)).max())
        if dist < 1e-5:
            break
    return dist, rate, (nu + mu < .02 * G).any(), len(set(kinds)) > 1, n


end, res, fail = time.time() + float(sys.argv[2]), [], 0
while time.time() < end:
    q = network()
    if q is None:
        fail += 1
    else:
        res.append(q)
q = np.array(res, float)
print(f"networks {len(q)} (integration failed {fail}), several cities {int((q[:, 4] > 1).sum())}, mixed rows {int(q[:, 3].sum())}, with a city vaccinating at < 2 % of Gamma {int(q[:, 2].sum())}")
print(f"not at the equilibrium at the end: {int((q[:, 0] > 1e-5).sum())}, largest distance {q[:, 0].max():.1e};  eigenvalue with real part >= 0: {int((q[:, 1] <= 0).sum())}, slowest rate {q[:, 1].min():.1e}")

# control: chain with three stages, beta = (321, 0, 0), r = (300, 1, 1), delta = 1
f = lambda t, w: np.r_[(1 - w.sum()) - 321 * w[0] * w[1], 321 * w[0] * w[1] - 300 * w[1], 300 * w[1] - w[2], w[2] - w[3]]
s = solve_ivp(f, (0, 1500), [.9, .001, .02, .02], method="LSODA", rtol=1e-9, atol=1e-13, t_eval=np.linspace(1300, 1500, 4000))
print(f"CONTROL three stages: x between {s.y[0].min():.3f} and {s.y[0].max():.3f} for t in 1300..1500 (keeps oscillating)")
