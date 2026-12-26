"""Critical R0 for "infectious exactly 1, susceptible again exactly 6 after infection" (block D of instab.py in PR 329).
Reviewer's own check: counts zeros of (C) with the argument principle and solves (C) on the imaginary axis directly."""
import mpmath as m, numpy as np
f = lambda z, R0: 1 + (R0-1)/6*(1 - m.exp(-6*z))/z - (1 - m.exp(-z))/z
def count(R0, x0=1e-7, x1=3., y0=.02, y1=40., n=4000):
    p = np.concatenate([np.linspace(x0, x1, n) + 1j*y0, x1 + 1j*np.linspace(y0, y1, n),
                        np.linspace(x1, x0, n) + 1j*y1, x0 + 1j*np.linspace(y1, y0, n)])
    v = np.array([complex(f(m.mpc(q), R0)) for q in p]); a = np.angle(v[1:]/v[:-1])
    return int(round(a.sum()/(2*np.pi))), round(float(abs(a).max()), 2)
print("R0: (zeros with Re > 0 and 0.02 < Im < 40, largest phase step, must be below pi)")
for R0 in (1.05, 1.3, 1.5, 1.55, 2, 3, 10): print(R0, count(R0))
s = m.findroot(lambda w, R0: [m.re(f(m.mpc(0, w), R0)), m.im(f(m.mpc(0, w), R0))], (.6, 1.5))
print("zero i*w on the imaginary axis: w =", m.nstr(s[0], 9), " R0 =", m.nstr(s[1], 9))
