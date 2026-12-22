"""Theorem 1: every eigenvalue at the endemic equilibrium has real part <= -min_i min(f_i, de_i); lower bound for f from W."""
import numpy as np
from model import *

rng = np.random.default_rng(1)
N, viol, viol_f, viol_reg, wrong_max, wrong_mean, done = 20000, 0, 0, 0, 0, 0, 0
tight, slower, faster = [], 0, 0
while done < N:
    P = random_network(rng, rng.choice([.3, 1, 2]))
    if radius(P) < 1 + 1e-6:
        continue
    done += 1
    f, de, ga = force(P), P["de"], P["ga"]
    a = rate(P)
    J = np.abs(jacobian(P)).max()
    eps = 1e-10 * J
    m = np.minimum(f, de).min()
    viol += a < m - eps
    tight.append(a / m)
    # explicit bound for f: f >= (R0-1) w / max(tau w)
    val, vec = np.linalg.eig(P["W"] / ga)
    w = np.abs(vec[:, np.argmax(val.real)])
    tau = 1 / ga + 1 / de
    R0 = radius(P)
    viol_f += (f < (R0 - 1) * w / (tau * w).max() * (1 - 1e-9)).any() or (f > (R0 - 1) * w / (tau * w).min() * (1 + 1e-9)).any()
    reg = min(region_rate(*t) for t in zip(f, ga, de))
    viol_reg += a < reg - 1e-6 * reg - eps
    alone = [one_city(*t)[0] for t in zip(f, ga, de)]
    slower += a < min(alone) * (1 - 1e-6) - eps
    faster += a > max(alone) * (1 + 1e-6) + eps
    # deliberately wrong claims, must be refuted by the search
    wrong_max += a < np.maximum(f, de).min() - eps
    wrong_mean += a < ((f + de) / 2).min() - eps
q = np.quantile(tight, [0, .01, .5, .99])
print(f"{done} networks with R0 > 1, 1 to 6 cities")
print(f"a* < min(f, de): {viol}     a* < rate of the regions: {viol_reg}     f outside the explicit bounds: {viol_f}")
print("a*/min(f, de): min %.6f, 1%% %.4f, median %.3f, 99%% %.3g" % tuple(q))
print(f"controls (wrong claims): a* >= min_i max(f, de) fails {wrong_max} times, a* >= min_i (f+de)/2 fails {wrong_mean} times")
print(f"network slower than every city alone with the same f: {slower}, faster than every one: {faster}")

print("\nOne city with f = de, i.e. R0 = 2 + de/ga: bound attained")
for ga, de in [(1, .5), (1, .01), (.2, 3)]:
    P = dict(W=np.array([[ga * (2 + de / ga)]]), ga=np.array([ga]), de=np.array([de]))
    print(f"ga={ga} de={de}: a* = {rate(P):.12f}")

print("\nOne-way ring of n equal cities (ga = 1): a*/(one-city rate); the regions give the limit n -> infinity")
for R0, de in [(1.05, .01), (1.3, .01), (2, .01), (5, .01), (5, .0001)]:
    out = []
    for n in (1, 2, 5, 20, 80, 320):
        W = np.roll(np.eye(n), 1, axis=0) * R0
        P = dict(W=W, ga=np.ones(n), de=np.full(n, de))
        out.append(rate(P))
    f = de * (R0 - 1) / (1 + de)
    one = one_city(f, 1, de)[0]
    print(f"R0={R0} de={de}: " + " ".join(f"{a / one:.4f}" for a in out) + f"  | regions {region_rate(f, 1, de, 40001) / one:.4f}, min(f,de) {min(f, de) / one:.4f}")
