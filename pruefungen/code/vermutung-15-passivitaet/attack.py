"""Search for a violation, joint over rates, R0, q and state.  Floating point proposes, exact rational arithmetic decides.

Part 1, theorems 1 and 2: E = (1-q) E0 + q E1 (identities.py shows V' <= E + decaying terms) must be <= 0 on 0 < x <= X0, z >= 0.
Part 2, the rest of kappa >= gamma: V' of the function of pull requests 46 and 56, on its set z >= 0 (floating point only).
Together the two parts are the whole claim for kappa >= gamma.  Zero rates, kappa = gamma, nu + mu = Gamma, R0 exactly on the bound,
states down to 1e-12 and nearly no infected are drawn on purpose.
Controls: the same functions outside their domain must fail.       Usage: python3 attack.py SEED SECONDS
"""
import sys
import time
from collections import Counter

import numpy as np

from model import F, Reduced
from attack_ranges import draw, rows
from identities import energy

np.seterr(divide='ignore', invalid='ignore')
rng = np.random.default_rng(int(sys.argv[1]))
END = time.time() + float(sys.argv[2])


def pick_G(top, low):
    lo = float(low)
    hi = min(float(top), 1e4) if top is not None else 1e4
    if top is not None and rng.random() < .4:
        return top
    if low > 1 and rng.random() < .3:
        return low * (1 + F(1, 10**6))
    ex = np.exp(rng.uniform(np.log(1e-3), np.log(1e3)))
    G = lo + ex if low > 1 else (1 + ex)**.5
    return F(float(min(max(G, lo * (1 + 1e-12)), hi)))


class Floats:
    """the numbers of Reduced that energy() uses, as floats and vectorised over states"""
    def __init__(self, M):
        for key in 'al ka ga de nu m l h Z0 th P A e0 b2 zs'.split():
            setattr(self, key, float(getattr(M, key)))
        self.total = float(M.total)


def E_all(M, X, typ, mu0, mu1, form_term=False):
    """relative size of E0 and E1 at X = (g / G, share of the infected in what is left, log rho)"""
    G = (1 + M.P)**.5                                      # sh = 0 gives 0/0 for rho in energy(); those rows are dropped below
    g, sh, rho = X[:, 0] * G, X[:, 1], np.exp(X[:, 2])
    T = M.total - M.l * g * g
    a = sh * T / (M.ga / M.m + rho * M.al / M.m)
    e, v, z = a, rho * a, (1 - sh) * T
    s, u = g * g, g * g - 1
    size = 1e-300 + (1 + v + e) * u * u + (g - 1)**2 * (1 + M.P + e + v) / M.P + (g * np.sqrt(rho) - 1 / np.sqrt(rho))**2 + 1e-7 * (s * rho + 1 / rho + v * s)
    E0 = energy(M, g, e, v, z, 'mu', mu0, 0)
    E1 = energy(M, g, e, v, z, typ, mu1, 1)
    if form_term:                                          # - (delta/l) Q for form (*), xi' = theta1 / b2; positive when b2 > 0
        th1 = (1 + M.Z0) * (z - M.zs - M.Z0 * M.l * u) + M.Z0 * (v - 1 + M.h * M.l * u)
        E1 = E1 + M.de / M.l * M.e0 * th1**2 / M.b2
        size = size + abs(M.de / M.l * M.e0 * th1**2 / M.b2)
    bad = (T <= 0) | (e <= 0)
    return np.where(bad, -1, E0 / size), np.where(bad, -1, E1 / size)


def states(n):
    c = rng.integers(0, 4, n)
    g = np.where(c == 0, 10**rng.uniform(-6, 0, n), np.where(c == 1, 1 - 10**rng.uniform(-9, 0, n), rng.random(n)))
    c = rng.integers(0, 4, n)
    t = 10**rng.uniform(-12, 0, n)
    sh = np.where(c == 0, t, np.where(c == 1, 1 - t, rng.random(n)))
    return np.c_[np.clip(g, 1e-9, 1), np.clip(sh, 0, 1), rng.normal(size=n) * rng.choice([1e-4, .01, .3, 2, 8], n)]


def move(X):
    Y = X + rng.normal(size=X.shape) * rng.choice([1e-6, 1e-4, .01, .1], size=(len(X), 1)) * (rng.random(X.shape) < .6)
    return np.c_[np.clip(Y[:, 0], 1e-9, 1), np.clip(Y[:, 1], 0, 1), np.clip(Y[:, 2], -40, 40)]


def exact(M, x, typ, mu0, mu1, which, G):
    """sign of E0 or E1 in rational arithmetic at the proposed state"""
    g, sh, rho = F(float(x[0])) * G, F(float(x[1])), F(float(np.exp(x[2])))
    T = M.total - M.l * g * g
    a = sh * T / (M.ga / M.m + rho * M.al / M.m)
    if a <= 0:
        return False
    return energy(M, g, a, rho * a, (1 - sh) * T, 'mu' if which == 0 else typ, mu0 if which == 0 else mu1, which) > 0


def violated(M, G, row):
    _, mu0, typ, mu1 = row[:4]
    f = Floats(M)
    for which in (0, 1):
        score = lambda X: E_all(f, X, typ, float(mu0), float(mu1))[which]
        X = states(1200)
        v = score(X)
        keep = np.argsort(-v)[:60]
        X, v = X[keep], v[keep]
        for _ in range(25):
            Y = move(X)
            vy = score(Y)
            better = vy > v
            X, v = np.where(better[:, None], Y, X), np.where(better, vy, v)
        for i in np.argsort(-v)[:3]:
            if exact(M, X[i], typ, mu0, mu1, which, G):
                return True
    return False


def rest_violated(M, G, shrink=1.):
    """the region left to pull request 56: slow vaccination rewritten as births nu, recoveries kappa - nu, gamma - nu"""
    al, k, g_, d, b = float(M.al), float(M.ka - M.nu), float(M.ga - M.nu), float(M.de), float(M.nu)
    q, R0 = float(M.q), float(G * G)
    r, gg = al + k + b, g_ + b
    xs = 1 / R0
    a_ = (b + d) * (1 - xs) / (r + d * (1 + al / gg))
    y_ = al * a_ / gg
    z_ = 1 - xs - a_ - y_
    J_, D = r * a_, d * z_
    if k - g_ > 1e-9 * k:
        ms, rs = np.array([al, k - g_]) / (al + k - g_), np.array([g_, al + k])
        # (P - r1)(P - r2) = delta [m1 (P - r2) + m2 (P - r1)]
        B, C = rs.sum() + d, rs.prod() + d * (ms[0] * rs[1] + ms[1] * rs[0])
        root = (B * B - 4 * C)**.5
        Ps = np.array([2 * C / (B + root), (B + root) / 2])
        coef = 1 - d / (Ps[:, None] - rs)
        S = (ms / (Ps[:, None] - rs)**2).sum(1)
    else:
        ms, rs, Ps = np.array([1., 0.]), np.array([g_, g_]), np.array([g_ + d])
        coef, S = np.zeros((1, 2)), 1 / np.array([d * d])
    n = 4000
    W = np.where(rng.random((n, 4)) < .3, 10**rng.uniform(-9, 0, (n, 4)), rng.dirichlet(np.ones(4), n))
    near = np.array([xs, a_, y_, z_]) * np.exp(rng.normal(size=(n, 4)) * rng.choice([1e-3, .03, .3, 2], size=(n, 1)))
    W = np.where(rng.random((n, 1)) < .6, near, W)
    W /= W.sum(1, keepdims=True)

    def score(W):
        x, a, y, z = W.T
        J = x * J_ / xs * ((1 - q) * a / a_ + q * y / y_)
        dx, da, dy, dz = b * (1 - x) + d * z - J, J - r * a, al * a - gg * y, k * a + g_ * y - (d + b) * z
        parts = [(1 - xs / x) * dx, (1 - a_ / a) * da, q * J_ / (al * a_) * (1 - y_ / y) * dy]
        size = sum(abs(t) for t in parts) + 1e-300
        ok = np.ones(len(W), bool)
        for l, P in enumerate(Ps):
            pre = P / (P - d)
            ell = pre * (coef[l, 0] * (ms[0] * a + y) + coef[l, 1] * ms[1] * a + z)
            dell = pre * (coef[l, 0] * (ms[0] * da + dy) + coef[l, 1] * ms[1] * da + dz)
            es = P * (1 - xs) / (P + b)
            lam = (P - d) / (d * d * S[l] * P) * es / z_
            t = shrink * D * lam * (1 - xs) / (P + b) * (1 / es - 1 / np.where(ell > 0, ell, 1)) * dell
            ok &= ell > 0
            parts.append(t)
            size += abs(t)
        return np.where(ok, sum(parts) / size, -1)
    v = score(W)
    keep = np.argsort(-v)[:60]
    W, v = W[keep], v[keep]
    for _ in range(25):
        Y = W * np.exp(rng.normal(size=W.shape) * rng.choice([1e-4, .01, .1, .5], size=(len(W), 1)) * (rng.random(W.shape) < .6))
        Y /= Y.sum(1, keepdims=True)
        vy = score(Y)
        W, v = np.where((vy > v)[:, None], Y, W), np.where(vy > v, vy, v)
    return v.max() > 1e-8


C = Counter()
while time.time() < END:
    side = 'k>=g' if rng.random() < .6 else 'k<g'
    par = draw(rng, side)
    M = Reduced(par, F(4), F(1))
    al, ka, ga, de, nu, mu = par
    todo = rows(M)
    in_sat1 = nu + mu >= M.Gamma or (ga - nu) * (al + ka - nu) <= de * (ka - nu)
    if side == 'k>=g' and in_sat1 != bool(todo):
        print('TABLE DOES NOT COVER THEOREM 1', par)
    for row in todo:
        if row[4] is not None and row[4] <= 1:
            continue                                       # nu + mu = 0 in (a): no R0 > 1 allowed
        G = pick_G(row[4], row[5])
        M = Reduced(par, G * G, F(1))
        C[row[0], 'sets'] += 1
        if violated(M, G, row):
            C[row[0], 'violated'] += 1
            print('VIOLATION', row[0], [float(t) for t in par], float(G))
        if row[4] is not None and row[4] < 300 and side == 'k<g':
            G = 10 * row[4]
            C['control: ' + row[0] + ' with sqrt(R0) ten times the bound', 'sets'] += 1
            C['control: ' + row[0] + ' with sqrt(R0) ten times the bound', 'violated'] += violated(Reduced(par, G * G, F(1)), G, row)
    if side == 'k>=g' and not todo:
        G = pick_G(None, F(1))
        M = Reduced(par, G * G, F(float(rng.choice([0, 1, rng.random()]))))
        C['rest, function of pull request 56', 'sets'] += 1
        if rest_violated(M, G):
            C['rest, function of pull request 56', 'violated'] += 1
            print('VIOLATION rest', [float(t) for t in par], float(G), float(M.q))
        C['control: rest, one weight divided by four', 'sets'] += 1
        C['control: rest, one weight divided by four', 'violated'] += rest_violated(M, G, .25)
        X = states(20000)
        name = 'control: rest, function of theorem 1 with form (*), q = 1'
        C[name, 'sets'] += 1
        C[name, 'violated'] += E_all(Floats(M), X, '*', 0., 0., True)[1].max() > 1e-6

for name in sorted({k[0] for k in C}):
    print(f"{name}: {C[name, 'sets']} parameter sets, violated in {C[name, 'violated']}")
