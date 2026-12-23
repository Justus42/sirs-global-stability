"""Equilibrium of a ring given by a rates file: R0, conditions (K), (Z), (B), and its slowest exponents (all modes of the ring).
usage: equilibrium.py rates-file n [start-file-out eps seed]   (optional: write the disturbed equilibrium as start for fullsim)"""
import os
import sys
import mpmath as mp
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import export  # noqa: E402

R = [x.split() for x in open(sys.argv[1]) if x[0] != '#']
n = int(sys.argv[2])
eq, R02 = export.equilibrium(R)
print('R0 = %s' % mp.nstr(mp.sqrt(R02), 8))
for (S, g, i, d, u, w), ((x, y, z), (A, F, B, r, e)), nm in zip([[mp.mpf(s) for s in r] for r in R], eq, 'MC'):
    tau = ((r-e)+mp.sqrt((r-e)**2+4*g*d))/(2*g)
    q1 = r-g*tau
    L, Mm = r*e-g*d, S*e
    eps = min(S, r*Mm/L, (e*Mm+S*r*r+g*d*(r+S+e))/(r*r+e*e+2*g*d))
    P = 1/x
    print('%s: x* %s y* %s z* %s F* %s q1 %s | (K) %s  (Z) %s, muS/(2 q1) = %s  (B) %s' % (
        nm, *(mp.nstr(v, 6) for v in (x, y, z, F, q1)), S <= q1, S <= 2*q1, mp.nstr(S/2/q1, 4), F < eps*(1+P) and F < 2*(eps-S+S*P)))
K = len(R)
ev = []
for k in range(n):
    J = np.zeros((3*K, 3*K), complex)
    for c, (_, Q) in enumerate(eq):
        A, F, B, r, e = map(float, Q)
        i, p = 3*c, 3*((c-1) % K)+1
        J[i, i], J[i, i+2], J[i+1, i], J[i+1, i+1], J[i+2, i+1], J[i+2, i+2] = -A-F, B, r, -r, e, -e
        t = np.exp(-2j*np.pi*k/n) if c == 0 else 1
        J[i, p] += -F*t
        J[i+1, p] += r*t
    ev += list(np.linalg.eigvals(J))
ev = np.array(ev)
ev = ev[np.argsort(-ev.real)]
print('slowest exponents of the equilibrium per unit of time:', np.round(ev[:5], 4))
if len(sys.argv) > 3:
    X = np.tile([float(v) for xyz, _ in eq for v in xyz], (n, 1))
    X *= np.exp(float(sys.argv[4])*np.random.default_rng(int(sys.argv[5])).normal(size=X.shape))
    with open(sys.argv[3], 'w') as o:
        o.write('%d %d\n' % (K, n)+''.join(' '.join(r)+' %.17g\n' % float(xyz[1]) for r, (xyz, _) in zip(R, eq)))
        np.savetxt(o, X, fmt='%.17g')
