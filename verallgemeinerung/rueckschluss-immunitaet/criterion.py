"""The criterion of the report. P = (1-I)/S = 1 + R/S, D f(t) = f(t+1) - f(t).
A twin needs DP(t) != 0 for all t, and its rate is d + e with
e = (-m' - 1 + m beta I + P - d m P)/m,  m = DP/(d DP - beta DI),  which must be constant in t."""
import numpy as np
from exact import N, beta, simulate


def e_of_t(t, S, I, B, d, n):
    P = (1 - I) / S
    DP, DI = P[n:] - P[:-n], I[n:] - I[:-n]
    k = len(DP)
    m = DP / (d * DP - B[:k] * DI)
    dm = np.gradient(m, t[1] - t[0], edge_order=2)
    return DP, (-dm - 1 + m * B[:k] * I[:k] + P[:k] - d * m * P[:k]) / m


z = np.load("results/twin.npz")
DP, e = e_of_t(z["t"], z["S1"], z["I"], z["B1"], 1.0, 1000)
print("twin example (1.10 y of data): DP between %.3f and %.3f (no zero); e(t) between %.5f and %.5f (true value 1)" % (DP.min(), DP.max(), e[3:-3].min(), e[3:-3].max()))
for name, p, u, burn, years in [
        ("biennial attractor", dict(R0=5.0, a=0.2, g=365 / 14, d=0.1), (0.24, 1e-3), 300, 4),
        ("after introduction", dict(R0=2.0, a=0.1, g=365 / 7, d=1.0), (0.999, 1e-3), 0, 6)]:
    if burn:
        _, s, i = simulate(p, u, burn)
        u = (s[-1], i[-1])
    t, S, I = simulate(p, u, years)
    DP, e = e_of_t(t, S, I, beta(t, p), p["d"], N)
    print(f"{name}: sign changes of DP in {years} years: {(np.diff(np.sign(DP)) != 0).sum()}, first at t = "
          f"{t[np.argmax(np.diff(np.sign(DP)) != 0)]:.2f} y; e(t) 10-90% range {np.percentile(e,10):.2f}..{np.percentile(e,90):.2f} (not constant)")
