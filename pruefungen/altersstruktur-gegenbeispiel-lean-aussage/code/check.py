"""Independent floating-point check of Statement.lean (rates B). A hint, not a proof.

Works with the unnormalised equations (2.1) including the death rate, written from the Lean file.
"""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq

W = 27.0
CUTS = [0, 20, 21, 22, 24, 27]

def b1(a): return 2000.0 if 20 <= a < 21 else 1.0
def b2(s, B): return 200 / (3 * B) if s >= 24 else 0.0
def mu(a): return 0.0 if a < 24 else 1 / (27 - a)
def gam(a): return 10.0 if a < 20 or a >= 22 else 0.0
def dl(a): return 10.0 if 21 <= a < 22 else 0.0
def surv(a): return 1.0 if a < 24 else (27 - a) / 3

def equilibrium(J, B, end=27 - 1e-6):
    """Solve the equations with force b1(a)*J. Extra unknown: integral of b2*I. Rates frozen per piece."""
    y = np.array([B, 0.0, 0.0, 0.0]); low = 0.0; tot = 0.0
    for lo, hi in zip(CUTS, CUTS[1:]):
        hi = min(hi, end); mid = (lo + hi) / 2
        f, g, d, k = b1(mid) * J, gam(mid), dl(mid), b2(mid, B)
        def rhs(a, y):
            S, I, R, _ = y
            m = mu(a) if lo >= 24 else 0.0
            return [-(m + f) * S + d * R, f * S - (m + g) * I, g * I - (m + d) * R, k * I]
        s = solve_ivp(rhs, (lo, hi), y, method="LSODA", rtol=1e-11, atol=1e-15 * B, max_step=0.5)
        low = min(low, s.y[:3].min() / B)
        tot = max(tot, max(abs(s.y[:3, i].sum() - B * surv(t)) for i, t in enumerate(s.t)) / B)
        y = s.y[:, -1]
    return y[3], low, tot

print("net reproduction:", quad(lambda a: 2 / 51 * surv(a), 0, 27, points=[24])[0])
for B in (1.0, 1000.0):
    F = lambda x: equilibrium(np.exp(x), B)[0] / np.exp(x) - 1
    xs = np.linspace(np.log(1e-5), np.log(50), 160)
    v = [F(x) for x in xs]
    roots = [np.exp(brentq(F, xs[i], xs[i + 1], xtol=1e-13)) for i in range(len(xs) - 1) if v[i] * v[i + 1] < 0]
    print(f"B={B}: sign changes at J =", [f"{r:.8g}" for r in roots])
    for J in roots:
        out, low, tot = equilibrium(J, B)
        print(f"   J={J:.8g}: integral/J-1={out / J - 1:.1e}, min(S,I,R)/B={low:.1e}, |S+I+R-N|/B<={tot:.1e}")

# R0 from (3.21): integral of b2 N(s) * U(s), U(s) = int_0^s exp(-int_e^s gamma) b1(e) de, U' = b1 - gamma U.
u20 = (1 - np.exp(-200)) / 10
c = u20 + 2000 + 1                      # U(22): no recovery between 20 and 22
extra = quad(lambda x: 200 / 9 * (5 - x) * (c - 0.1) * np.exp(-10 * x), 2, 5, epsabs=1e-18, epsrel=1e-12)[0]
print(f"R0 - 10 = {extra:.6e}  (closed form with (3.21))")

# R0 as spectral radius of the discretised operator of Lean's nextGen, without using separability.
def grid(n):
    x, w = np.polynomial.legendre.leggauss(n)
    pts, wts = [], []
    for lo, hi in zip(CUTS, CUTS[1:]):
        pts.append((hi - lo) / 2 * x + (hi + lo) / 2); wts.append((hi - lo) / 2 * w)
    return np.concatenate(pts), np.concatenate(wts)
G = lambda a: 10 * (min(a, 20) + max(a - 22, 0))
for n in (40, 120, 360):
    x, w = grid(n)
    beta = np.array([[b1(a) * b2(s, 1.0) for s in x] for a in x])
    N = np.array([surv(s) for s in x]); g = np.array([G(s) for s in x])
    # inner kernel exp(-(G(s)-G(e))) for e<s; diagonal weight one half
    E = np.where(x[None, :] < x[:, None], np.exp(-(g[:, None] - g[None, :]).clip(0)), 0) + 0.5 * np.eye(len(x))
    K = (beta * (N * w)[None, :]) @ (E * w[None, :])
    v = np.ones(len(x))                 # power iteration, K is nonnegative
    for _ in range(30):
        v = K @ v; r = v.max(); v /= r
    print(f"discretised operator, {len(x)} points: spectral radius {r:.5f}")

# Control: same program, immunity never lost (SIR), where the paper's theory gives exactly one equilibrium.
dl = lambda a: 0.0
F = lambda x: equilibrium(np.exp(x), 1.0)[0] / np.exp(x) - 1
v = [F(x) for x in np.linspace(np.log(1e-5), np.log(50), 160)]
print("control without loss of immunity: sign changes =", sum(p * q < 0 for p, q in zip(v, v[1:])))
