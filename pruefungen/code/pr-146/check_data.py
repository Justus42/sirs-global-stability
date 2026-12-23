"""Own check of the fields of `Certificate` with the numbers in the Lean files. Wave: exact rational bounds
with polynomial arithmetic. Derivative and inverse: own integration in floating point, compared with the data.
Usage: check_data.py FOLDER_OF_CERTIFICATE"""
import sys
import numpy as np
from fractions import Fraction as F
from scipy.integrate import solve_ivp
from decode import load

D = load(sys.argv[1]); n = 200; S = 1 << 68; tau = F(D['T'], S); m = F(1995, 10000); c = F(2847, 10**6)
print('tau - 1 =', float(tau - 1))


def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r


def add(*ts):
    r = [F(0)]*max(len(t) for _, t in ts)
    for k, t in ts:
        for i, x in enumerate(t): r[i] += k*x
    return r


der = lambda a: [i*x for i, x in enumerate(a)][1:]
l1 = lambda a: sum(abs(x) for x in a)
# defect of the wave, d/ds = 8 d/dt.
worst = [F(0)]*2; gap = F(0); lo = [F(9)]*2; hi = [F(0)]*2
ts = [F(i, 16) for i in range(17)]
ev = lambda p, t: sum(x*t**i for i, x in enumerate(p))
for k in range(8):
    W = D['waves'][k]
    for j in range(n):
        z, q, zp, qp = W[j]['z'], W[j]['q'], W[j-1]['z'], W[j-1]['q']
        qz = mul(qp, zp)                                           # scale S^2
        r1 = add((8, mul(der(z), qz)), (-tau*m, add((1, [x*S for x in qz]), (-1, [x*S*S for x in z]))))   # z' qp zp - tau m (qp zp - z), scale S^3
        r2 = add((8*S, der(q)), (-tau*c, add((1, [S*S]), (-1, mul(q, z)))))                               # q' - tau c (1 - q z), scale S^2
        # |20 q'/q - tau 20 c (1/q - z)| = 20 |r2|/q ;  |z'/z - tau m(1/z - 1/(qp zp))| = |r1| / (z qp zp)
        for a, p in enumerate((z, q)):
            v = [float(ev(p, float(t)))/S for t in ts]
            lo[a] = min(lo[a], F(min(v))); hi[a] = max(hi[a], F(max(v)))
        worst[0] = max(worst[0], l1(r1)/F(S)**3/(F(8, 100)*F(92, 100)*F(8, 100)))
        worst[1] = max(worst[1], 20*l1(r2)/F(S)**2/F(92, 100))
        N = D['waves'][k+1][j] if k < 7 else D['waves'][0][j-1]
        for a in 'zq':
            d = abs(F(sum(W[j][a]) - N[a][0], S))
            if k < 7: assert d == 0, 'pieces do not fit'
            else: gap = max(gap, d)
print('defect z %.2e, q %.2e (allowed 1e-13)' % tuple(map(float, worst)))
print('close %.2e (allowed 4e-15)' % float(gap)); print('sampled range z %.4f %.4f, q %.4f %.4f' % (lo[0], hi[0], lo[1], hi[1]))

# The same wave integrated from its start with an own right-hand side, and the derivative with it.
mf, cf, tf = float(m), float(c), float(tau); prv = lambda v: np.roll(v, 1, axis=0)
z0 = np.array([w['z'][0]/S for w in D['waves'][0]]); q0 = np.array([w['q'][0]/S for w in D['waves'][0]])


def f(s, Y):
    Y = Y.reshape(2*n, -1); z, q = np.exp(Y[:n, :1]), np.exp(Y[n:, :1]/20); V = Y[:, 1:]; e = 1/(prv(q)*prv(z))
    dx = mf*(1/z - e); dy = 20*cf*(1/q - z)
    dV1 = mf*(-V[:n]/z + e*(prv(V[:n]) + prv(V[n:])/20)); dV2 = -cf*V[n:]/q - 20*cf*z*V[:n]
    return tf*np.vstack([np.hstack([dx, dV1]), np.hstack([dy, dV2])]).ravel()


Y0 = np.hstack([np.r_[np.log(z0), 20*np.log(q0)][:, None], np.eye(2*n)])
sol = solve_ivp(f, (0, 1), Y0.ravel(), method='RK45', rtol=1e-9, atol=1e-11, t_eval=[k/8 for k in range(9)])
vmax = smax = rmax = 0
for k in range(1, 9):
    Y = sol.y[:, k].reshape(2*n, -1); V = np.zeros((2*n, 2*n)); st = D['starts'][k-1]
    for j in range(n):
        for a in (0, 1):
            for p in range(30): V[j+a*n, (j-p//2) % n + n*(p % 2)] = st[2*j+a][p]/2**36
    W = D['waves'][k-1]; ze = np.array([sum(w['z'])/S for w in W]); qe = np.array([sum(w['q'])/S for w in W])
    print('s=%d/8: wave in Lean data against own integration %.1e, derivative %.1e' % (
        k, max(abs(np.exp(Y[:n, 0]) - ze).max(), abs(np.exp(Y[n:, 0]/20) - qe).max()), abs(V - Y[:, 1:]).sum(1).max()))
    vmax = max(vmax, abs(V).sum(1).max())
    w = np.r_[mf*(1/ze - 1/(prv(qe)*prv(ze))), 20*cf*(1/qe - ze)]; smax = max(smax, abs(w).max())
    rmax = max(rmax, (tf*mf*(1.05/(prv(qe)*prv(ze)) - 1/ze)).max())
print('at the ends of the pieces: max row sum of V %.3f (2.6), speed %.3f (1.5), rate %.3f (1.6)' % (vmax, smax, rmax))
P = np.zeros((2*n, 2*n))
for j in range(n): P[j, (j-1) % n] = P[n+j, n+(j-1) % n] = 1
for name, VV in (('data', V), ('own derivative', Y[:, 1:])):
    M = np.zeros((401, 401)); M[:400, :400] = VV - P; M[:400, 400] = w; M[400, 199] = 1
    A = np.zeros((401, 401))
    for j in range(n): A[:, j] = D['A'][2*j]; A[:, n+j] = D['A'][2*j+1]
    A[:, 400] = D['last']; A /= 2**13
    print('%s: |A| %.1f (3600), |1 - A M| %.4f (0.2)' % (name, abs(A).sum(1).max(), abs(np.eye(401) - A@M).sum(1).max()))
print('not_const: max z/min z = %.3f' % (z0.max()/z0.min()), 'at', z0.argmax(), z0.argmin())
