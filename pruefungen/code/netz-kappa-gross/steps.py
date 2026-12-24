"""Each single estimate in steps 2-7 on dense grids (mpmath intervals for step 2)."""
import numpy as np
from mpmath import iv, mpf
iv.dps = 30
# g(z) = ln(2+z) - (1-ln z/2)^2 z > 0 on (0,1]: rigorous by bisection. near 0: Y increasing, so use endpoints
def g_low(a, b):  # ln(2+z) and Y both increase
    a, b = iv.mpf(a), iv.mpf(b); return (iv.log(2 + a) - (1 - iv.log(b) / 2) ** 2 * b).a
N = 20000; mn = min(g_low(mpf(i) / N, mpf(i + 1) / N) for i in range(N)); print("step 2, interval lower bound of ln(2+z)-Y on (0,1]:", mn, "> 0:", mn > 0)
Yf = lambda z: (1 - np.log(z) / 2) ** 2 * z
b = np.linspace(0, 1, 2001)[1:, None]; z = np.linspace(0, 1, 2001)[1:-1][None]
f = np.log(1 + b + b * b * z) - b * Yf(z); print("step 2, beta<1: min f/beta(1-z)^2", (f / b / (1 - z) ** 2).min())
# step 3, t<1
be = np.exp(np.linspace(-12, 0, 1500))[:, None]; et = np.linspace(0, 1, 3001)[1:-1][None]; d = 1 + be
t = d * (1 - et) ** 2 - (1 - et) + 1 - be; ok = (t > 0) & (d * (1 - et) >= t)
print("step 3, t(1+d eta) < 1 where R>=t:", (t * (1 + d * et))[ok].max(), " count", ok.sum(), "; without R>=t max:", (t * (1 + d * et))[t > 0].max())
print("   d^2 eta^2 - b - 2 b d eta max (must be <0), relative:", ((d * d * et**2 - be - 2 * be * d * et) / (be + d * d * et**2))[ok].max())
# t>=1 at zeta=1
for nm, B in (("3", np.exp(np.linspace(-12, 0, 1500))[:, None]), ("4", np.exp(np.linspace(0, 12, 1500))[:, None])):
    T = 1 + np.exp(np.linspace(-6, 14, 3000))[None]; D = 1 + B; R = np.sqrt(D * (T + B)); q = np.maximum(1, B); ok = R >= T
    print(f"step {nm}, t>=1: max (t^2+t)/(q(t+2b+1+2R)) where (9):", ((T * T + T) / (q * (T + 2 * B + 1 + 2 * R)) * ok).max())
B = np.exp(np.linspace(0, 12, 1500))[:, None]; D = 1 + B; t = (1 - et) * (1 - D * et)
print("step 4, t<1: max t(1+d eta/b)/(1-eta):", ((t * (1 + D * et / B) / (1 - et))[t > 0]).max())
# step 5 concavity and limits, through K itself
def K(b, z, s):
    c = np.where(z >= 1, z**-.5, 1 - np.log(z) / 2); d = 1 + b; q = np.maximum(1, b); e = np.where(b <= 1, s + 1 - (1 - b) * z, s + b)
    return np.log(s) + z / s - 1 - (d + c * c * (s + b * z) - 2 * c * np.sqrt(d * e)) / q, d * e >= c * c * s * s
rng = np.random.default_rng(3); n = 2000000
z = np.exp(-rng.exponential(rng.choice([.1, 1, 6], n))); s = np.exp(rng.normal(0, 1, n) * rng.choice([.1, 1, 5], n)) * np.where(rng.random(n) < .5, z, 1)
b1, b2 = rng.random((2, n)); m = K((b1 + b2) / 2, z, s)[0] - (K(b1, z, s)[0] + K(b2, z, s)[0]) / 2; print("step 5 concave in beta on [0,1], min midpoint excess/scale:", (m / (1 + s + z / s)).min())
a1, a2 = rng.random((2, n)); f = lambda a: K(1 / a, z, s)[0]; m = f((a1 + a2) / 2) - (f(a1) + f(a2)) / 2; print("step 5 concave in 1/beta on (0,1], min:", (m / (1 + s*np.log(z)**2 + z / s)).min())
mono = 0
for _ in range(20):
    b1, b2 = np.sort(rng.random((2, n)), axis=0); mono += (K(b1, z, s)[1] & ~K(b2, z, s)[1]).sum()
print("step 5: (9) holds at smaller beta but not at larger beta<=1:", mono)
k, ok = K(0 * z, z, s); Ys = (1 - np.log(np.minimum(s, 1)) / 2) ** 2 * s
print("step 6: s>1 with (9) at beta=0:", (ok & (s > 1 + 1e-12)).sum(), " min K-(1-Y(s)):", (k - (1 - Ys))[ok].min(), " states", ok.sum())
k, ok = K(0 * z + 1, z, s); print("step 7: min K at beta=1 where (9):", k[ok].min(), " min K/(1-z)^2", (k / (1 - z) ** 2)[ok & (z < .999)].min(), "states", ok.sum())
w = np.exp(np.linspace(-9, 5, 4000)); z7 = np.exp(-2 * w); c = 1 + w
s1 = (1 + np.sqrt(1 + 2 * c * c)) / c**2          # chi^2 s^2 = 2(1+s)
J = lambda r: 2 * np.log(r) + z7 / r**2 - 3 + 2 * c - c * c * z7 - (c * r) ** 2 + 2 * c * r
print("step 7(ii): w<=1 iff s1>=1:", ((s1 >= 1) == (w <= 1)).all(), " min J(right end)/w w<=1:", (J(np.ones_like(w)) / w)[w <= 1].min(), " w>1:", J(np.sqrt(s1))[w > 1].min())
W = w[w < 1][:, None]; Z = np.exp(-2 * W); C = 1 + W; S1 = s1[w < 1][:, None]; S = 1 + np.linspace(0, 1, 2001)[None] * (S1 - 1)
Kp = 1 / S - Z / S**2 - C * C + 2 * C / np.sqrt(2 * (1 + S)); K7 = np.log(S) + Z / S - 3 - C * C * S - C * C * Z + 2 * C * np.sqrt(2 * (1 + S))
neg = Kp[:, 0] < 0; up = (np.diff(np.sign(np.where(abs(Kp) < 1e-13, 0, Kp)), axis=1) > 0)
print("step 7(iii): K' changes from - to +:", up.sum(), "; zeta<=5/8 where K'(1)<0:", Z[neg].max() if neg.any() else None, "; K''(1) max there:", (-1 + 2 * Z - C / 4)[neg].max(), "; min K/w:", (K7 / W).min(), "; K at s1 min:", K7[:, -1].min())
