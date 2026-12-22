"""Check of PR 55, theorems 1 and 2 and the spectral regions. Written without looking at the author's numbers.

No equation is solved for the equilibrium: x*, ga, de are chosen, y* and z* follow, and the rows of W are scaled
so that (x*, y*, z*) is an equilibrium. Every network with R0 > 1 arises this way, including extreme ones.
"""
import sys
import numpy as np
from mpmath import mp, matrix, eig

np.seterr(divide="ignore", invalid="ignore")      # l = -de_i exactly: such cities have nu_i = 0 and are skipped

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 55)


def build(x, ga, de, S):
    y = de * (1 - x) / (ga + de)
    z = ga * (1 - x) / (ga + de)
    W = S * (ga * y / x / (S @ y))[:, None]
    f = W @ y
    J = np.block([[x[:, None] * W - np.diag(ga + f), -np.diag(f)], [np.diag(ga), -np.diag(de)]])
    return W, f, y, z, J


def pattern(n):
    """Irreducible pattern: random cycle plus random extra edges, weights over many decades."""
    p = rng.permutation(n)
    S = np.zeros((n, n))
    S[p, np.roll(p, 1)] = 1
    S = np.maximum(S, rng.random((n, n)) < rng.choice([0, .3, 1]))
    return S * 10 ** rng.uniform(-3, 3, (n, n))


def sample(width):
    n = rng.integers(1, 8)
    ga, de = 10 ** rng.uniform(-width, width, (2, n))
    if rng.random() < .3:                       # x* close to 1 (threshold) or close to 0 (huge R0)
        x = 1 - 10 ** rng.uniform(-5, -.3, n)
    else:
        x = 10 ** rng.uniform(-4, -.001, n)
    return x, ga, de, pattern(n)


def sharp(x, ga, de, S, digits=60):
    """Spectral abscissa and bound with 60 digits."""
    mp.dps = digits
    n = len(x)
    x, ga, de = ([mp.mpf(float(v)) for v in q] for q in (x, ga, de))
    y = [d * (1 - a) / (g + d) for a, g, d in zip(x, ga, de)]
    J = matrix(2 * n, 2 * n)
    f = [ga[i] * y[i] / x[i] for i in range(n)]
    for i in range(n):
        s = sum(mp.mpf(float(S[i, j])) * y[j] for j in range(n))
        for j in range(n):
            J[i, j] = x[i] * mp.mpf(float(S[i, j])) * f[i] / s
        J[i, i] -= ga[i] + f[i]
        J[i, n + i] = -f[i]
        J[n + i, i], J[n + i, n + i] = ga[i], -de[i]
    top = max(mp.re(l) for l in eig(J, left=False, right=False))
    return -top, min(f + de)


N = 40000
count = dict(thm1=0, region=0, thm2=0, wrong_max=0, wrong_region=0, wrong_thm2=0)
low, recheck = np.inf, 0
for k in range(N):
    x, ga, de, S = sample(rng.choice([.5, 2, 3]))
    W, f, y, z, J = build(x, ga, de, S)
    n = len(x)
    l, V = np.linalg.eig(J)
    a, m = -l.real.max(), min(f.min(), de.min())
    noise = 1e-13 * np.abs(J).max() * 2 * n
    if a < m * (1 + 1e-6) + noise:              # too close for double precision: decide with 60 digits
        recheck += 1
        A, M = sharp(x, ga, de, S)
        count["thm1"] += A < M * (1 - mp.mpf(10) ** -25)
        low = min(low, float(A / M))
    else:
        low = min(low, a / m)
    count["wrong_max"] += a < np.maximum(f, de).min() - noise
    # regions |l + ga + f + f ga/(l+de)| <= ga, tested in the city with the largest |nu| of each eigenvector
    if np.linalg.cond(V) < 1e6:
        nu = np.abs(V[:n]) / y[:, None]
        i = nu.argmax(0)
        lhs = np.abs(l + ga[i] + f[i] + f[i] * ga[i] / (l + de[i]))
        err = 1e-7 * (ga[i] + f[i] + np.abs(l) + f[i] * ga[i] / np.abs(l + de[i])) * (1 + np.abs(J).max() / np.abs(l + de[i]) * 1e-6)
        count["region"] += (lhs > ga[i] + err).any()
        count["wrong_region"] += (lhs > .7 * ga[i] + err).any()
    # theorem 2
    tau = 1 / ga + 1 / de
    e, w = np.linalg.eig(W / ga)
    q = e.real.argmax()
    R0, w = e[q].real, np.abs(w[:, q])
    if R0 - 1 > 1e-7:
        lo, hi = (R0 - 1) * w / (tau * w).max(), (R0 - 1) * w / (tau * w).min()
        tol = 1e-6
        # error of the eigenvector is only controlled relative to its largest entry
        ok = w > 1e-8 * w.max()
        count["thm2"] += ((f < lo * (1 - tol)) | (f > hi * (1 + tol)))[ok].any()
        count["wrong_thm2"] += (f[ok] < 1.2 * lo[ok]).any()
print(f"{N} networks, 1 to 7 cities, {recheck} decided with 60 digits; smallest a*/min(f,de) = {low:.9f}")
print("violations: theorem 1 %(thm1)d, regions %(region)d, theorem 2 %(thm2)d" % count)
print("controls (wrong claims): max instead of min %(wrong_max)d, regions 30%% smaller %(wrong_region)d, lower bound 1.2 times larger %(wrong_thm2)d" % count)

# local search that pushes a*/min(f, de) down
best = np.inf
for start in range(12):
    n = 1 + start % 4
    mask = pattern(n) > 0
    v = rng.normal(0, 1, 3 * n + n * n)

    def value(v):
        x = 1 / (1 + np.exp(np.clip(v[:n], -12, 12)))
        ga, de = np.exp(np.clip(v[n:3 * n], -7, 7)).reshape(2, n)
        W, f, y, z, J = build(x, ga, de, np.exp(np.clip(v[3 * n:].reshape(n, n), -12, 12)) * mask)
        return -np.linalg.eigvals(J).real.max() / min(f.min(), de.min())
    c, step = value(v), 1.
    for it in range(2500):
        w = v + step * rng.normal(size=v.size) * (rng.random(v.size) < .4)
        d = value(w)
        if d < c:
            v, c, step = w, d, min(step * 1.3, 2)
        else:
            step = max(step * .985, 1e-7)
    # the minimiser exploits rounding errors: recompute the end point with 60 digits
    x = 1 / (1 + np.exp(np.clip(v[:n], -12, 12)))
    ga, de = np.exp(np.clip(v[n:3 * n], -7, 7)).reshape(2, n)
    A, M = sharp(x, ga, de, np.exp(np.clip(v[3 * n:].reshape(n, n), -12, 12)) * mask)
    print(f"  start {start}, {n} cities: double {c:.9f}, 60 digits 1 + {mp.nstr(A / M - 1, 6)}")
    best = min(best, A / M)
print(f"local search from 12 starts: smallest a*/min(f,de) with 60 digits = 1 + {mp.nstr(best - 1, 6)}")
