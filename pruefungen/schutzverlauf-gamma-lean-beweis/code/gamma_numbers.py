"""Own numerical checks for SIRS.GammaProtection. No error bounds, only a hint. Needs numpy, scipy, mpmath."""
import numpy as np, mpmath as mp
from scipy.stats import gamma

print("1. Memory N for 1 < k < 2: falling, nonnegative, and (N*f)(t) = int_0^t (P - T f)")
for k, r in [(1.1, 2.0), (1.5, 0.3), (1.9, 1.0)]:
    th = 1 / r
    dens = lambda s, u: mp.mpf(r)**s / mp.gamma(s) * u**(s - 1) * mp.exp(-r * u)
    surv = lambda s, u: mp.gammainc(s, r * u, mp.inf, regularized=True)
    rest = lambda s, u: s * th * surv(s + 1, u) - u * surv(s, u)      # int_u^inf surv
    N = lambda u: th**2 * dens(2 - k, u) - 2 * th * surv(2 - k, u) + rest(2 - k, u)
    grid = [N(mp.mpf(x) * th) for x in np.geomspace(1e-4, 25, 200)]
    err = 0
    for t in (0.2 * th, 1.5 * th, 6 * th):
        a = 1 / (2 - mp.mpf(k))                                     # u = x**a removes the singularity of N at 0
        left = mp.quad(lambda x: N(x**a) * dens(k, t - x**a) * a * x**(a - 1), [0, (t / 2)**(1 / a), t**(1 / a)])
        right = mp.quad(lambda s: surv(k, s) - k * th * dens(k, s), [0, t / 2, t])
        err = max(err, abs(left - right))
    print(f"   k={k} r={r}: falling {all(a >= b for a, b in zip(grid, grid[1:]))}, min {mp.nstr(min(grid), 3)}, largest error {mp.nstr(err, 2)}")

print("2. Kaluza weights for k <= 1: c >= 0, beta falling, beta >= 1/sigma")
for k, h in [(0.3, 0.1), (0.7, 0.05), (1.0, 0.1)]:
    n = 600; p = gamma.sf(np.arange(n + 1) * h, k); c = np.zeros(n)
    for m in range(n): c[m] = p[m + 1] - c[:m] @ p[m:0:-1]
    b = 1 - np.concatenate([[0], np.cumsum(c)]); s = gamma.sf(np.arange(200000) * h, k).sum()
    print(f"   k={k} h={h}: min c {c.min():.1e}, last beta {b[-1]:.6f}, 1/sigma {1 / s:.6f}")
k = 1.5; p = gamma.sf(np.arange(3) * 0.1, k); print(f"   k=1.5 (must fail): c_1 = {p[2] - p[1] ** 2:.4f}")

print("3. Courses, mean protection 10, infectious during the first unit of time, R0 = 3; equilibrium S = 0.3333, F = 0.2")
def course(k, a, b, R=3.0, T=10.0, h=0.05, end=1500):
    n = int(end / h); m = min(n, int(60 * T / h)); u = np.arange(m) * h
    # weights exact for piecewise constant J
    edge = np.arange(m + 1) * h; G = lambda x: x * gamma.sf(x, k, scale=T / k) + T * gamma.cdf(x, k + 1, scale=T / k)
    Q = np.diff(G(edge)); lam = np.where((u >= a) & (u < b), 1.0, 0); lam *= R / lam.sum()
    J = np.zeros(m + n); J[m - int(1 / h):m] = 0.02; S = np.zeros(n); F = np.zeros(n)
    Qr, lr = Q[::-1], lam[::-1]
    for i in range(n):
        w = J[i:i + m]; S[i] = 1 - Qr @ w; F[i] = lr @ w; J[m + i] = S[i] * F[i]
    return S, F
for k in (0.5, 1.5, 2.0, 30.0):
    S, F = course(k, 0, 1)
    q = len(S) // 10
    print(f"   k={k}: S in the last tenth {S[-q:].min():.4f} to {S[-q:].max():.4f}, F {F[-q:].min():.4f} to {F[-q:].max():.4f}")
