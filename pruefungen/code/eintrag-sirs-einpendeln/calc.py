"""Numbers quoted in the entry, and a simulation of gamma distributed protection. Floating point, not a proof.

S = 1 - Q * J, F = lam * J, J = S F, mean time of protection 10, R0 = 3. Usage: python3 calc.py
"""
import numpy as np
from scipy.stats import gamma

print("variation of shape 2, 3, 2.2:", 2**-.5, 3**-.5, 2.2**-.5, " sqrt(pi^2/8 - 1):", np.sqrt(np.pi**2 / 8 - 1))
print("level per 1000 and day, R0 = 3, T = 375 days:", 1000 * (1 - 1 / 3) / 375)


def bound(k):
    """The largest waveBound of ProtectionSpread/Statement.lean for the gamma distribution of shape k and rate 1."""
    w = np.linspace(1e-3, 200, 2_000_000)
    z = (1 - 1j * w) ** (-k)
    s, c = z.imag, z.real
    return (1 + 2 * w * k * (-s) / (s**2 + (1 - c)**2))[s < 0].max()


for k in (3, 2.2):
    print(f"shape {k}: the proof reaches R0 = {bound(k):.3f}")
for c, d in ((1, 1), (1, 10), (1, 1000)):
    print(f"two phases with rates {c}, {d}: variation {np.sqrt(1 / c**2 + 1 / d**2) / (1 / c + 1 / d):.4f}")

# Protection lasts 1 for nine people in ten and 9 for the tenth. The mean of sin(w x) is negative at w = 3 pi / 2,
# so ProtectionSpread.wavesExist gives waves, although the variation is far above 71 percent.
p, w = .9, 1.5 * np.pi
mean = p + 9 * (1 - p)
print("two values 1 and 9: variation", np.sqrt(p * (1 - mean)**2 + (1 - p) * (9 - mean)**2) / mean,
      " mean of the sine", p * np.sin(w) + (1 - p) * np.sin(9 * w))


def simulate(k, course, r0, end=600, h=.02):
    a = (np.arange(int(80 / h)) + .5) * h
    q = gamma.sf(a, k, scale=10 / k)
    lam = q.copy() if course == "like Q" else (a < 1).astype(float)
    lam *= r0 / (lam.sum() * h)
    n, m = int(end / h), len(a)
    new, s = np.zeros(m + n), np.empty(n)
    new[m - int(1 / h):m] = .05
    qr, lr = q[::-1] * h, lam[::-1] * h
    for i in range(n):
        s[i] = 1 - qr @ new[i:i + m]
        new[m + i] = s[i] * (lr @ new[i:i + m])
    tail = s[-int(100 / h):]
    return tail.min(), tail.max()


for k in (2, 3, 30):
    for course in ("like Q", "first unit"):
        low, high = simulate(k, course, 3.)
        print(f"shape {k}, infectivity {course}: S between {low:.4f} and {high:.4f} in the last 100 of 600 time units")
