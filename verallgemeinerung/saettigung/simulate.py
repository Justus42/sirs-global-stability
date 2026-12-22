"""Random SIRS networks (type A) followed until they settle.  Hint, not a proof.
  python3 simulate.py CASE SEED SECONDS
  sharp : g(y) = y/(1-y)^p, .5 < p < .99, i.e. steeper than linear but (1-y)g(y)/y decreasing, f(x) = x
  flat  : f(x) = x/(1+cx), c = 20..1000 (criterion (X) fails), g saturating
  convex: control, g(y) = y^3 + eps*y (condition violated)"""
import sys, time
import numpy as np
from scipy.integrate import solve_ivp
case, seed, secs = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]); rng = np.random.default_rng(seed)
t0 = time.time(); runs = settled = 0; worst = 0
while time.time() - t0 < secs:
    n = int(rng.integers(1, 6)); ga, de = 10 ** rng.uniform(-1, 1, (2, n)); mu = rng.choice([0, 1]) * 10 ** rng.uniform(-2, 0, n)
    A = np.where(rng.random((n, n)) < .4, 10 ** rng.uniform(-1, 1, (n, n)), 0); A[np.arange(n), (np.arange(n) + 1) % n] += .3
    if case == "sharp":
        p = rng.uniform(.5, .99, n); g = lambda y: y / np.maximum(1 - y, 1e-12) ** p; f = lambda x: x
    elif case == "flat":
        c = 10 ** rng.uniform(1.3, 3, n); k = 10 ** rng.uniform(-1, 1.5, n); g = lambda y: y / (1 + k * y); f = lambda x: x * (1 + c) / (1 + c * x)
    else:
        eps = 10 ** rng.uniform(-3, -1, n); g = lambda y: y ** 3 + eps * y; f = lambda x: x
    T = 1 + ga / (de + mu); ys = rng.uniform(.02, .98, n) / T; X = 1 - T * ys
    W = A * ((ga + mu) * ys / (f(X) * (A @ g(ys))))[:, None]
    def F(t, s):
        y, z = s[:n], s[n:]; x = 1 - y - z; J = f(np.maximum(x, 0)) * (W @ g(np.maximum(y, 0)))
        return np.r_[J - (ga + mu) * y, ga * y - (de + mu) * z]
    P = rng.dirichlet([.5] * 3, n); P = np.maximum(P, 1e-3); P /= P.sum(1, keepdims=True)
    e = np.r_[ys, ga * ys / (de + mu)]
    r = solve_ivp(F, (0, 3000), np.r_[P[:, 1], P[:, 2]], method="LSODA", rtol=1e-8, atol=1e-11)
    if not r.success: continue
    d = np.abs(r.y[:, -1] - e).max()
    if d > 1e-3 and case != "convex":                    # slow or not converging?  ten times longer
        r = solve_ivp(F, (0, 30000), r.y[:, -1], method="LSODA", rtol=1e-10, atol=1e-13); d0, d = d, np.abs(r.y[:, -1] - e).max()
        hh = 1e-6; Jm = np.array([(F(0, e + hh * v) - F(0, e - hh * v)) / (2 * hh) for v in np.eye(2 * n)])
        print(f"  slow run: distance {d0:.1e} at t = 3000, {d:.1e} at t = 33000, largest real part at equilibrium {np.linalg.eigvals(Jm).real.max():.1e}")
    runs += 1; settled += d < 1e-3; worst = max(worst, d)
print(f"{case:7s} seed {seed}: {settled} of {runs} runs end at the prescribed equilibrium, largest remaining distance {worst:.1e}")
