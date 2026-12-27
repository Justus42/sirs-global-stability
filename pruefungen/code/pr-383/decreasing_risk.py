"""Reviewer check of Section 4 (PR 383): zeta = I + D, I ~ Exp(c), D with NON-INCREASING risk
(H on [0,1], then eta < H).  Claim in the text: condition (b), Re P^(i w) >= 0, always holds.  It does not."""
import mpmath as mp
import numpy as np
import waves

def lap(c, H, eta, m):  # E exp(-s zeta); m = numpy or mpmath
    def f(s):
        q = m.exp(-(H + s))
        return c / (c + s) * (H * (1 - q) / (H + s) + q * eta / (eta + s))
    return f

mean = lambda c, H, eta, m=np: 1 / c + (1 - m.exp(-H)) / H + m.exp(-H) / eta
print("Largest R0 bound of Satz 2 (1 = condition (b) not violated)")
for c in (.25, 1., 4., 20.):
    for H in (.1, .5, 1., 2.):
        for r in (.01, .1):
            f = lap(c, H, r * H, np); T = mean(c, H, r * H)
            w, b = waves.best(f, T)
            if b > 1.0005:
                print(f"  c={c:<5} H={H:<4} eta={r*H:<6.3g} T={T:9.3f} w={w:.4f}  bound {b:.4f}")
print("One example with intervals (rigorous): c=1/4, H=1/2, eta=1/20")
iv = mp.iv; iv.dps = 40
c, H, eta, w = iv.mpf(1) / 4, iv.mpf(1) / 2, iv.mpf(1) / 20, iv.mpf(9) / 2
eH = iv.exp(-H); C, S = eH * iv.cos(w), -eH * iv.sin(w)          # q = exp(-(H+iw)) = C + iS
def mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def inv(a): n = a[0]**2 + a[1]**2; return (a[0] / n, -a[1] / n)
t1 = mul((H * (1 - C), -H * S), inv((H, w))); t2 = mul((eta * C, eta * S), inv((eta, w)))
fz = mul(mul((c, iv.mpf(0)), inv((c, w))), (t1[0] + t2[0], t1[1] + t2[1]))
print("  E sin(w zeta) = -Im f^ in", -fz[1], "at w = 9/2")
s = 1j * 4.5; num = lap(.25, .5, .05, np)(s)
rng = np.random.default_rng(3); n = 20_000_000
e = rng.exponential(size=n); D = np.where(e < .5, e / .5, 1 + (e - .5) / .05); z = rng.exponential(4., n) + D
print(f"  closed form {-num.imag:.6f}, Monte Carlo {np.sin(4.5*z).mean():.6f} +- {np.sin(4.5*z).std()/n**.5:.6f}")
waves.LAWS["falling risk"] = (lap(.25, .5, .05, np), mean(.25, .5, .05))
print("Waves for this law (construction of Satz 2):")
for fr in (.1, .5, .97):
    waves.wave("falling risk", fr)
print("Control, mixtures of exponentials (D = 0 with 20%): bound stays 1")
for c in (.25, 1., 20.):
    f = lambda s: c / (c + s) * (.2 + .5 * 3 / (3 + s) + .3 * .1 / (.1 + s))
    print(f"  c={c}: {waves.best(f, 1/c + .5/3 + 3)[1]:.4f}")
