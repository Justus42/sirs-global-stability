"""Slow limit, one city: exact limit k_c(beta) of the storage-function method (SATZ.md, section 3).
G(m) = (zeta(1-m)+beta)/(1-beta) - ln zeta + ln beta + env(m),  zeta = (1+(k-1)beta)/(1+(k-1)m),
env = concave envelope on (0,1] of f(q) = -ln q - C/q, C = beta/(1-beta). The method works iff sup_m G <= 0."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
def envelope(m, C):
    f = lambda q: -np.log(q) - C/q
    if C >= .5: return f(m), None
    s = lambda t: -1/t + C/t**2
    t = brentq(lambda t: f(1.) - f(t) - s(t)*(1 - t), C*1e-3, 2*C)     # chord from t to 1 is tangent at t
    return np.where(m <= t, f(m), (f(t)*(1 - m) + f(1.)*(m - t))/(1 - t)), t
def grid(b): return np.unique(np.r_[b*np.geomspace(1e-3, .9999, 3000), b*(1 + np.geomspace(1e-4, 1/b - 1 - 1e-9, 12000)), 1 - np.geomspace(1e-10, .5, 3000)])
def G(m, k, b):
    e, t = envelope(m, b/(1-b)); z = (1+(k-1)*b)/(1+(k-1)*m); return (z*(1-m)+b)/(1-b) - np.log(z) + np.log(b) + e
def kc(b, tol=1e-10):
    m = grid(b)
    if G(m, 1e12, b).max() < 1e-9: return np.inf, None
    k = np.exp(brentq(lambda l: G(m, np.exp(l), b).max() - tol, 0, np.log(1e12), xtol=1e-12)); return k, m[np.argmax(G(m, k*1.0001, b))]
if __name__ == "__main__":
    for b in [1e-6, 1e-4, 1e-3, .01, .02, .05, .1, .2, .3, .33, 1/3, .4, .7]: print(f'beta {b:.6g}  k_c {kc(b)[0]:.6g}')
    r = minimize_scalar(lambda x: kc(np.exp(x))[0], bounds=(np.log(.005), np.log(.08)), method='bounded', options=dict(xatol=1e-8)); b = np.exp(r.x); k, m = kc(b)
    t = envelope(np.array([m]), b/(1-b))[1]; d = (1-m)/(1-t)
    print(f'minimum: k_c = {k:.6f} at beta = {b:.5f}; critical pressure: phi = {b*(1-t)/((1-b)*t):.4f} for {100*d:.1f} % of the time, 0 otherwise')
    bs = np.r_[np.geomspace(1e-9, 1/3, 400), np.linspace(.34, .99, 60)]; print('k = 22.5: largest G over 460 values of beta:', max(G(grid(x), 22.5, x).max() for x in bs))
