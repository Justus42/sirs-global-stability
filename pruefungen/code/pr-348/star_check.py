"""Reviewer's check for pull request 348, sections 1 and 2: the protection curve that violates (*).

Part 1 is rigorous (ball arithmetic, monotone upper sums, own code); the rest is floating point.
"""
import numpy as np
from flint import arb, ctx, fmpq

ctx.prec = 80


def upper(A, w, s, delta, cells=8000):
    """Rigorous upper bound of Psi for one sharp pulse per period 2 (F is increasing)."""
    w, s = arb(fmpq(*w)), arb(fmpq(*s))
    total, norm = arb(0), 1 - (-2 * arb.pi()).exp()
    for i in range(1, cells + 1):
        t = arb(fmpq(2 * i, cells))
        y = (t - 1) / w
        if y < -1:
            tri = arb(0)
        elif y < 0:
            tri = (1 + y) * (1 + y) / 2
        elif y < 1:
            tri = 1 - (1 - y) * (1 - y) / 2
        else:                       # also when undecided: 1 is an upper bound
            tri = arb(1)
        F = (1 - delta) * tri + delta * (1 - (-arb.pi() * t).exp()) / norm
        total += (s + F).log()
    return total / cells + (1 + 1 / s).log().log()


print("1. rigorous upper bounds of Psi")
for A, w, s in ((60, (9, 25), (9, 100)), (100, (1, 3), (1, 25)), (1000, (1, 5), (1, 500))):
    u = upper(A, w, s, 1 / (1 + A * arb(fmpq(*w))))
    print("   geometric weights  A=%4d: Psi <= %.6f  negative: %s" % (A, float(u.upper()), bool(u < 0)))
print("   bounded zeta: n odd <= N, weight 1/n, A = sum 1/n in [A0, A0+0.001], delta = 1/(1+pi A w/4)")
for A0, w, s in ((60, (9, 25), (9, 100)), (80, (7, 20), (3, 50)), (100, (1, 3), (1, 25))):
    A = arb(A0 + 0.0005, 0.0005)
    u = upper(A, w, s, 1 / (1 + arb.pi() * A * arb(fmpq(*w)) / 4))
    # sum_{odd n<=N} 1/n = ln(N)/2 + (ln 2 + gamma)/2 + o(1)
    lnN = 2 * A0 - np.log(2) - np.euler_gamma
    print("   A0=%4d: Psi <= %.6f  negative: %s   N about 10^%.0f" % (A0, float(u.upper()), bool(u < 0), lnN / np.log(10)))

print("2. whole chain from the definition, A = 5 (no violation expected)")
A, w, s = 5.0, 0.3, 0.1
q, n = np.tanh(A), np.arange(1, 400001, 2)
wt = q ** n / n
wt *= (1 - 1 / (1 + A * w)) / A
d = 1 / (1 + A * w)
print("   total mass", wt.sum() + d)
rng = np.random.default_rng(0)
om = np.r_[rng.uniform(0.01, 3, 5), rng.uniform(3.2, 40, 15)]
direct = [(wt * np.sin(n * o)).sum() * np.sinc(w * o / 2 / np.pi) ** 2 + d * np.pi * o / (o * o + np.pi ** 2) for o in om]
closed = [(1 - d) / 2 / A * np.arctan(2 * q * np.sin(o) / (1 - q * q)) * np.sinc(w * o / 2 / np.pi) ** 2 + d * np.pi * o / (o * o + np.pi ** 2) for o in om]
print("   E sin(w zeta): max difference sum/closed form %.1e, smallest value %.4f" % (np.abs(np.subtract(direct, closed)).max(), min(direct)))


def F0(t):
    y = (t - 1) / w
    tri = np.where(y < -1, 0, np.where(y < 0, (1 + y) ** 2 / 2, np.where(y < 1, 1 - (1 - y) ** 2 / 2, 1)))
    return tri


x = (np.arange(2000) + .5) / 1000
tail = np.r_[np.cumsum(wt[::-1])[::-1], 0]
Psum = np.zeros_like(x)          # sum_k P(2k + x)
for k in range(len(n)):
    Psum += tail[k + 1] + wt[k] * (1 - F0(x))
Psum += d * np.exp(-np.pi * x) / (1 - np.exp(-2 * np.pi))
Psum0 = tail[0] + tail[1:].sum() + d / (1 - np.exp(-2 * np.pi))     # at t = 0+
m = 1 / (s + Psum0)
S = 1 - m * Psum
psi = np.log(S).mean() + np.log(np.log(1 + 1 / s) / 2) - np.log(m / 2)
Fx = (1 - d) * F0(x) + d * (1 - np.exp(-np.pi * x)) / (1 - np.exp(-2 * np.pi))
print("   Psi from S = 1 - P*J: %.6f, formula (1): %.6f" % (psi, np.log(s + Fx).mean() + np.log(np.log(1 + 1 / s))))

print("3. sign of E sin(w zeta) on a fine grid, w <= 2/pi")
for A, w in ((60, .36), (60, 2 / np.pi), (1000, .2)):
    o = np.linspace(1e-4, 400, 4000001)
    d = 1 / (1 + A * w)
    at = np.arctan(np.clip(np.sinh(2 * A) if A < 300 else 1e300, 0, 1e300) * np.sin(o))
    v = (1 - d) / 2 / A * at * np.sinc(w * o / 2 / np.pi) ** 2 + d * np.pi * o / (o * o + np.pi ** 2)
    print("   A=%d w=%.3f: min of w*E sin %.2e" % (A, w, (v * o).min()))

print("4. threshold in A (floating point), delta as in the text / smallest admissible delta")
o = np.linspace(np.pi, 200, 200001)
xx = (np.arange(4000) + .5) / 2000


def best(A, small):
    b = 9
    for w in np.linspace(.1, .95, 35):
        if not small and w > 2 / np.pi:
            continue
        r = 1 / (A * w)
        if small:
            at = np.arctan(np.sinh(2 * A) * np.sin(o))
            r = max(0, (-at / 2 / A * np.sinc(w * o / 2 / np.pi) ** 2 * (o * o + np.pi ** 2) / (np.pi * o)).max())
        d = r / (1 + r)
        y = (xx - 1) / w
        tri = np.where(y < -1, 0, np.where(y < 0, (1 + y) ** 2 / 2, np.where(y < 1, 1 - (1 - y) ** 2 / 2, 1)))
        F = (1 - d) * tri + d * (1 - np.exp(-np.pi * xx)) / (1 - np.exp(-2 * np.pi))
        for s in np.geomspace(.003, 3, 50):
            b = min(b, np.log(s + F).mean() + np.log(np.log(1 + 1 / s)))
    return b


for A in (15, 20, 25, 45, 50, 55, 60):
    print("   A=%d: %.4f / %.4f" % (A, best(A, False), best(A, True)))
print("5. note in versuche/: density proportional to 1-cos (limit), S ~ s+F, best Psi over s")
u = (np.arange(20000) + .5) / 20000
f1 = u - np.sin(2 * np.pi * u) / 2 / np.pi
f2 = u - 2 / 3 / np.pi * np.sin(2 * np.pi * u) + np.sin(4 * np.pi * u) / 12 / np.pi
for nm, f in (("1-cos", f1), ("sin^4", f2)):
    v = [(np.log(s + f).mean() + np.log(np.log(1 + 1 / s)), s) for s in np.geomspace(1e-4, 1e3, 300)]
    print("   %s: variance %.4f (1/6 needed for s -> oo), min Psi %.2e at s=%.3g" % ((nm, f.var()) + min(v)))
