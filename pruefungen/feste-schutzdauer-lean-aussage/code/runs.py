import sys; sys.path.insert(0, sys.argv[1])
from sim import *
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import brentq
def wave(phi):                                  # only used as a past and for comparison
    s, c = np.sin(phi), np.cos(phi)
    E = lambda x, m: quad(lambda t: m*np.sin(t)**2/np.sqrt(1 - m*np.sin(t)**2), 0, x, epsabs=1e-13)[0]
    def C(m):
        d = np.sqrt(1 - m*s*s); b = sp.ellipkinc(phi, m); a = b*(1 - m*s**4)/(2*s*c*d); return a - a*a + b*E(phi, m)
    m = brentq(C, 1e-9, 1 - 1e-12, xtol=1e-15); d = np.sqrt(1 - m*s*s); b = sp.ellipkinc(phi, m); a = b*(1 - m*s**4)/(2*s*c*d)
    p = 2*sp.ellipk(m)/b; R = p*a*a - 2*b*E(np.pi/2, m)
    U = lambda t: a - b*m*s*sp.ellipj(b*(t - .5), m)[0]*sp.ellipj(b*(t + .5), m)[0]
    return p, R, U
eq = lambda r, R: (R - 1)/(R*r)                  # infections per unit of time at the equilibrium
r, R = 2.3, 3.37
print("A. Example r = 2.3, R0 = 3.37, past: the equilibrium, slightly tilted. No use of the formula.")
past = lambda u: eq(r, R)*(1 + .05*np.sin(2*u))
for dt in (.01, .005): S, F = run(r, R, 'fixed', 1500, dt, past); report(f"  fixed time, dt = {dt}", S, F, dt, r, R)
S, F = run(r, R, 'fixed', 1500, .01, lambda u: .02 + 0*u); report("  fixed time, other past", S, F, .01, r, R)
S, F = run(r, R, 'sirs', 300, .01, past); report("  ordinary SIRS, same past", S, F, .01, r, R)
print("B. Past from the formula, n = 1. phi is chosen so that r is a multiple of dt.")
phi = brentq(lambda x: wave(x)[0] - 3.314, 1.0, 1.1); p, R, U = wave(phi); r = p - 1
Jw = lambda t: U(t)*U(t - 1)/R
print(f"  r = {r:.6f}, R0 = {R:.6f}, S = U/R0 from {U(p/2)/R:.4f} to {U(0)/R:.4f}")
for dt in (.002, .001):
    S, F = run(r, R, 'fixed', 331.4, dt, Jw); t = np.arange(len(S))*dt
    print(f"  dt = {dt}: largest deviation from the formula in 100 periods: S {abs(S - U(t)/R).max():.2e}, F {abs(F - U(t - 1)).max():.2e}")
S, F = run(r, R, 'fixed', 1200, .002, lambda u: eq(r, R)*(1 + .05*np.sin(2*u))); report("  fixed time, past NOT from the formula", S, F, .002, r, R)
S, F = run(r, R, 'sirs', 300, .002, Jw); report("  ordinary SIRS, same past", S, F, .002, r, R); print(f"    S(0): fixed time {U(0.)/R:.4f}, ordinary SIRS {S[0]:.4f}; F(0) = {F[0]:.4f} and {U(-1.):.4f}")
print("C. Control: same past, R0 = 1.3, where the fixed time should settle.")
S, F = run(2.3, 1.3, 'fixed', 1500, .01, lambda u: eq(2.3, 1.3)*(1 + .05*np.sin(2*u))); report("  fixed time", S, F, .01, 2.3, 1.3)
print("D. Ordinary SIRS with mean r: share whose protection ends before the infectious time 1 is over")
for r in (1.5, 2.3, 5, 9): print(f"  r = {r}: {1 - np.exp(-2/r)*(1 + 2/r):.3f}")
