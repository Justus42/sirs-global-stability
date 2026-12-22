"""Check of PR 55, sections 3, 5a to 5c, 6 and 7: limit laws, ring, table, wave bound, constant 3.9. Own code."""
import math
import numpy as np
from scipy.linalg import expm
from pr055_core import endemic, jac, rate, grow, rho

rng = np.random.default_rng(155)


ln = lambda s, *n: np.exp(rng.normal(0, s, n))


def net(n, R0=None, ring=False, s=1.):
    W = ln(s, n, n)
    if ring:
        W = W * (np.roll(np.eye(n), 1, axis=1) + 1e-300)
    ga = ln(s, n)
    return (W if R0 is None else W * R0 / rho(W, ga)), ga


print("5a. largest |a*/r - 1| over 60 networks (half of them rings), 1 to 5 cities")
nets = [(*net(1 + k % 5, 1., k % 2 == 1), None) for k in range(60)]
nets = [(W, ga, ln(1, len(ga))) for W, ga, _ in nets]
for e in (1e-1, 1e-2, 1e-3, 1e-4):
    print(f"   R0-1={e:g}: {max(abs(rate(W * (1 + e), ga, de) / grow(W * (1 + e), ga) - 1) for W, ga, de in nets):.2e}")

print("5b. slow waning: law against eigenvalues, 60 networks, 1 to 6 cities, R0 from 1.2 to 6")
cases = []
for k in range(60):
    W, ga = net(1 + k % 6, rng.uniform(1.2, 6), k % 3 == 2)
    cases.append((W, ga, ln(1, len(ga))))
for eps in (1e-4, 1e-6, 1e-8):
    worst_re = worst_im = 0
    worst_slow, count_ok, share = np.inf, 0, []
    for W, ga, d in cases:
        n = len(ga)
        # limit eps -> 0 taken first: phi solves phi = W (phi/(ga (1+phi/d)))
        phi = W @ (d / ga)
        for _ in range(20000):
            new = W @ (phi / (ga * (1 + phi / d)))
            if np.abs(new / phi - 1).max() < 1e-15:
                break
            phi = new
        u = phi / (ga * (1 + phi / d))                             # y*/eps
        P = (1 / (1 + phi / d))[:, None] * W * u / (ga * u)[:, None]
        w, V = np.linalg.eig(P.T)
        B = np.abs(V[:, np.argmin(np.abs(w - 1))])
        N = (B / ga).sum()
        Om = math.sqrt((B * phi).sum() / N)
        h = Om / ga - phi / Om
        q = np.linalg.lstsq(np.eye(n) - P, h, rcond=None)[0]
        rh = .5 * ((B * phi / ga).sum() / N + (B * phi * d).sum() / (B * phi).sum() + (B * h * q).sum() / N)
        extra = .25 * (B[:, None] * P * (q[:, None] - q[None]) ** 2).sum() / N
        assert abs(extra - .5 * (B * h * q).sum() / N) < 1e-9 * rh
        l = np.linalg.eigvals(jac(W, ga, eps * d)[0])
        i = np.argmin(np.abs(l - 1j * Om * math.sqrt(eps)))
        worst_re = max(worst_re, abs(-l[i].real / eps / rh - 1))
        worst_im = max(worst_im, abs(l[i].imag / math.sqrt(eps) / Om - 1))
        rest = np.delete(l, [i, np.argmin(np.abs(l - l[i].conj()))])
        slow = rest[np.abs(rest) < math.sqrt(eps) * 1e-1 * Om]
        count_ok += len(slow) == n - 1 and len(rest) - len(slow) == n - 1
        if len(slow):
            worst_slow = min(worst_slow, (-slow.real).min() / eps / d.min())
    print(f"   eps={eps:g}: relative error rate {worst_re:.1e}, frequency {worst_im:.1e}; counts n-1/n-1/2 right in {count_ok} of 60; slow ones: smallest rate/(eps min d) = {worst_slow:.6f}")

print("5c. blocks: limit rate against separate blocks, 40 networks of 2 to 3 blocks, none critical")
def blocks():
    out = []
    for b in range(rng.integers(2, 4)):
        R = rng.uniform(1.3, 4) if b == 0 or rng.random() < .5 else rng.uniform(.1, .8)
        W, ga = net(rng.integers(1, 4), R)
        out.append((W, ga, ln(1, len(ga)), R))
    return out
errs = {e: 0 for e in (1e-3, 1e-5, 1e-7)}
for _ in range(40):
    bl = blocks()
    n = sum(len(b[1]) for b in bl)
    W0, p = np.zeros((n, n)), 0
    for W, *_r in bl:
        W0[p:p + len(W), p:p + len(W)] = W
        p += len(W)
    ga, de = np.concatenate([b[1] for b in bl]), np.concatenate([b[2] for b in bl])
    lim = min(rate(W, g, d) if R > 1 else min(-grow(W, g), d.min()) for W, g, d, R in bl)
    C = ln(1, n, n)
    for e in errs:
        errs[e] = max(errs[e], abs(rate(W0 + e * C, ga, de) / lim - 1))
print("   largest relative deviation: " + ", ".join(f"eps={e:g}: {v:.1e}" for e, v in errs.items()))

print("5c. critical city next to 1 to 3 supercritical ones: a*/(2 ga_k sqrt(tau_k eps g))")
for m in (1, 2, 3):
    W, ga = net(m, 2.5)
    d = ln(1, m + 1)
    g0 = float(ln(1, 1)[0])
    A = np.zeros((m + 1, m + 1))
    A[:m, :m], A[m, m] = W, g0
    c = ln(1, m)
    g = c @ endemic(W, ga, d[:m])
    row = []
    for e in (1e-5, 1e-7, 1e-9):
        X = A.copy()
        X[m, :m], X[:m, m] = e * c, e * ln(1, m)
        row.append(rate(X, np.r_[ga, g0], d) / (2 * g0 * math.sqrt((1 / g0 + 1 / d[m]) * e * g)))
    print(f"   {m} neighbours: " + " ".join(f"{v:.5f}" for v in row))

print("3. ring, ga=1, de=0.01, R0=1.05: a*(n cities)/a*(one city), and waves relative to sqrt(ga/de)")
for n in (1, 80, 320, 1280):
    f = .01 * .05 / 1.01                                   # circulant: solve one quadratic per mode
    q = 1 - np.exp(2j * np.pi * np.arange(n) / n)
    b, c = q + f + .01, .01 * (f + q) + f
    s = np.sqrt(b * b - 4 * c)
    l = np.r_[(-b + s) / 2, (-b - s) / 2]
    i = l.real.argmax()
    if n == 1:
        one = -l[i].real
    print(f"   n={n}: {-l[i].real / one:.4f}, |Im|/|Re|/10 = {abs(l[i].imag / l[i].real) / 10:.3f}")

print("6. table: halving time / period / waves (infectious 7 days; immunity 91, 365, 3650 days)")
for im in (91, 365, 3650):
    row = []
    for R in (1.5, 2, 3, 5):
        l = np.linalg.eigvals(jac(np.array([[R / 7]]), np.array([1 / 7]), np.array([1 / im]))[0])[0]
        hal, per = math.log(2) / -l.real, 2 * math.pi / abs(l.imag)
        row.append(f"{hal:.0f}/{per:.0f}/{hal / per:.2f} (rule {1.4 * im / R:.0f})")
    print(f"   {im}: " + "   ".join(row))
print("   does a higher R0 always settle faster? one city, 7 days, immunity 1 year, halving time in days:")
print("   " + "  ".join(f"R0={R:g}: {math.log(2) / rate(np.array([[R / 7]]), np.array([1 / 7]), np.array([1 / 365])):.2f}" for R in (5, 50, 150, 215, 250, 400, 1000)))

print("7. ga=1, R0=3: sup over t and all small deviations of distance(t) e^(eta t)/distance(0), max norm of (x, y, z)")
for de in (.3, .03, .003):
    J, f, *_ = jac(np.array([[3.]]), np.ones(1), np.array([de]))
    eta = min(f[0], de)
    S = np.array([[-1, -1], [1, 0], [0, 1.]])
    # unit ball of the max norm on x+y+z=0 is a hexagon; the sup is taken at its corners
    corners = np.array([[1, 0], [0, 1], [1, -1]]).T
    best = max(np.abs(S @ expm(J * t) @ corners).max() * math.exp(eta * t) for t in np.linspace(0, 6 / math.sqrt(de), 1500))
    print(f"   de={de}: {best:.3f}")
