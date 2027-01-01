"""Three states after an infection: fully protected (leaves at rate c), partly susceptible (sigma, leaves at rate d), fully
susceptible. x, p = shares of fully / partly susceptible, S = x + sigma p, z = 1-x-p.  For every infection pressure F:
  H = x + p - rho ln x + K(q),  q = ln x - ln(p)/sigma,   H' = -F (S-rho) + L + k(q) M,   k = K',
  L = c z - rho d p/x,   M = d p/x + d/sigma - c z/(sigma p).
Wanted: k with L + k M <= C ln(S/rho) for all x, p > 0, x + p <= 1. Then <ln S> >= ln rho = ln(<J>/<F>), which is (*).
For each q this is an interval for k. Prints the smallest (upper - lower) over q away from the equilibrium. Floating point."""
import numpy as np, sys
from scipy.optimize import brentq


def setup(c, d, s, rho):
    def S(F): p = 1/(d+s*F); z = 1/c; x = d*p/F; return (x+s*p)/(x+p+z)
    F = brentq(lambda F: S(F)-rho, 1e-12, 1e12, xtol=1e-14, rtol=1e-14)
    p = 1/(d+s*F); x = d*p/F; n = x+p+1/c; x /= n; p /= n; z = 1-x-p
    # gradients at the equilibrium: grad L + k grad M = C grad ln S
    Lx, Lp = -c+rho*d*p/x**2, -c-rho*d/x
    Mx, Mp = -d*p/x**2+c/(s*p), d/x+c/(s*p)+c*z/(s*p*p)
    A = np.array([[Mx, -1/rho], [Mp, -s/rho]]); k, C = np.linalg.solve(A, [-Lx, -Lp])
    return F, x, p, k, C


def interval(c, d, s, rho, q, C, lp):
    """lp: grid of ln p; returns lower, upper bound for k on the curve q"""
    lx = q+lp/s; x = np.exp(lx); p = np.exp(lp); ok = (x+p <= 1) & (lx > -600)
    x, p, lx = x[ok], p[ok], lx[ok]; z = 1-x-p; r = p/x
    # divide by 1+d r to keep numbers finite
    w = 1+d*r+c*z/p
    L = (c*z-rho*d*r)/w; M = (d*r+d/s-c*z/(s*p))/w; R = (C*np.log((x+s*p)/rho))/w
    up = np.where(M > 1e-13, (R-L)/np.where(M > 1e-13, M, 1), np.inf); lo = np.where(M < -1e-13, (R-L)/np.where(M < -1e-13, M, -1), -np.inf)
    return lo.max(initial=-np.inf), up.min(initial=np.inf)


def worst(c, d, s, rho, nq=241, n=20001):
    F, xe, pe, k, C = setup(c, d, s, rho); qe = np.log(xe)-np.log(pe)/s
    out = (np.inf, None)
    lp = -np.concatenate([[0], np.logspace(-9, np.log10(600), n)])
    for dq in np.concatenate([-np.logspace(-1.5, 2.3, nq//2), np.logspace(-1.5, 2.3, nq//2)]):
        q = qe+dq*max(1, 1/s*.3)
        lo, up = interval(c, d, s, rho, q, C, lp)
        g = (up-lo)/(1+abs(up)+abs(lo)) if np.isfinite(up) and np.isfinite(lo) else np.inf
        if g < out[0]: out = (g, dq, lo, up)
    return out, k, C, F


if __name__ == '__main__':
    part = int(sys.argv[1]); rng = np.random.default_rng(part)
    if part == 0:      # positive control: see control.py
        # close to the equilibrium: gap / dq^2 must settle at a positive number
        for s, c, rho in ((.1, 2, .5), (.5, .5, .2), (.7, 50, .9), (.02, 2, .97)):
            F, xe, pe, k, C = setup(c, 1., s, rho); qe = np.log(xe)-np.log(pe)/s; lp = np.sort(np.concatenate([np.log(pe)+np.linspace(-1, 1, 400001), -np.logspace(-9, 2, 4001)])); lp = lp[lp <= 0]
            print('near eq', s, c, rho, [float(f'{(up-lo)/dq**2:.4g}') for dq in (-.1, -.03, .03, .1) for lo, up in [interval(c, 1., s, rho, qe+dq, C, lp)]], flush=True)
    else:
        m = (np.inf,)
        for i in range(170):
            s, c, rho = rng.uniform(.005, .995), 10**rng.uniform(-3, 3), 1/(1+10**rng.uniform(-2, 2.5))
            o = worst(c, 1., s, rho, 161, 8001)[0]
            if o[0] < m[0]: m = (*o, s, c, rho)
            if o[0] <= 0: print('FAIL', o, s, c, rho, flush=True)
        print('170 random (s, c/d, rho): smallest gap', m)
