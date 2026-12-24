"""Adversarial search, one city: minimise F of (2) over rates, x* and state (S' by complex step from S and the model), scaled by squared log-distance."""
import sys; seed = sys.argv[1]; sys.argv = ['x', seed]
import numpy as np, net
from scipy.optimize import minimize
rng = net.rng
def F(v, full=False):
    al, ga, dk, w, ex, lP, ls, le, lv = v; al, ga = np.exp(al), np.exp(ga); ka = ga * (1 + np.exp(dk)); nu = ka / (1 + np.exp(w))
    de = max((ga - nu) * (al + ka - nu) / (ka - nu), 0) + np.exp(ex); r, m = al + ka, al + ga
    c = dict(kind='new', al=al, ka=ka, ga=ga, de=de, nu=nu, mu=0., p=0, k=ka, g=ga, n=nu, r=r, m=m, G=r * ga / m, A=nu + de, X=de / (nu + de))
    net.prep(c, 1 / (1 + np.exp(lP))); x, a, y = c['xs'] * np.exp(ls), c['as_'] * np.exp(le), c['ys'] * np.exp(lv)
    J = x * 1.0; f = np.array([c['A'] * (1 - x) - de * (a + y) - J, J - r * a, al * a - ga * y]); h = 1e-150 / max(1, abs(f).max())
    u, ok = net.U(c, x + 1j * h * f[0], a + 1j * h * f[1], y + 1j * h * f[2])
    if not ok: return None
    s = np.exp(ls); t1 = 1 / s - 1 + ls; t2 = (1 - 1 / s) * (1 - (f[0] + J) / c['Js']); t3 = u.imag / h
    return (t1 + t2 - t3), abs(t1) + abs(t2) + abs(t3)
def obj(v):
    if max(abs(v)) > 12: return 1e3
    try: q = F(v)
    except (AssertionError, FloatingPointError, ZeroDivisionError): return 1e3
    if q is None or not np.isfinite(q[0]): return 1e3
    return q[0] / (q[1] + 1e-12)
np.seterr(all='ignore'); best = []; neg = 0; import time; t0 = time.time(); k = 0; samp = 0
while time.time() - t0 < 5:
    q = obj(np.r_[rng.uniform(-6, 6, 6), rng.normal(size=3) * rng.choice([.1, 1, 4])]); samp += q < 999; neg += q < -1e-9
while time.time() - t0 < 30:
    v = np.r_[rng.uniform(-5, 5, 6), rng.normal(size=3) * rng.choice([.3, 1, 3])]
    if obj(v) > 999: continue
    o = minimize(obj, v, method='Nelder-Mead', options=dict(maxiter=700, xatol=1e-5, fatol=1e-13)); best.append((o.fun, o.x)); k += 1
best.sort(key=lambda t: t[0]); print(f"seed {seed}: {samp} random city/state pairs, negative {neg}; {k} descents over rates and state, lowest relative F {best[0][0]:.3e}")
import mpF
from mpmath import nstr
neg = 0; lows = []
for f, v in best[:25]:
    q = mpF.F(v)
    if q is None: continue
    neg += q[0] <= 0; lows.append(q[0] / q[1])
print(f"   the {len(lows)} lowest re-evaluated in 80 digits: nonpositive {neg}, lowest relative value {nstr(min(lows), 4)}")
import random
n = bad = 0; t0 = time.time(); lo = 9
while time.time() - t0 < 20:
    v = np.r_[rng.uniform(-10, 10, 6), rng.normal(size=3) * rng.choice([1e-6, 1e-2, 1, 4])]; q = mpF.F(v)
    if q is None: continue
    n += 1; bad += q[0] <= 0; lo = min(lo, q[0] / q[1])
print(f"   {n} further random states in 80 digits, rates up to e^10, down to 1e-6 from equilibrium: nonpositive {bad}, lowest relative {nstr(lo, 4)}")
