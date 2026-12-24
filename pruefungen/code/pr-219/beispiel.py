"""The example with 600 cities (SATZ.md, 7b). usage: beispiel.py net.json state.npz
state.npz (made by the author's wave.py) is only the start of the search, the result does not depend on where it came from."""
import json, sys, time, numpy as np
from fractions import Fraction as Q
from ring import Ring
N = json.load(open(sys.argv[1])); st = np.load(sys.argv[2]); n = N['pairs']
# exact: admissible rates, conditions, (M)
M, C = ({k: Q(v).limit_denominator(10**9) for k, v in N[c].items()} for c in 'MC')
print('exact: all rates >= 0', all(v >= 0 for c in (M, C) for v in c.values()), '; alpha, gamma+mu, delta+mu > 0', all(c['al'] > 0 and c['ga']+c['mu'] > 0 and c['de']+c['mu'] > 0 for c in (M, C)))
print('exact: M violates (A):', M['da']+M['dy']+M['eta'] > 0, ' (C):', M['de'] > 0, ' (B), needs nu = 0 or eta = 0:', M['nu'] > 0 and M['eta'] > 0, '; C satisfies (C):', C['de'] == 0)
D = lambda q: q*q-(M['de']+M['eta']+M['nu'])*q+M['eta']*M['nu']
rh, ro, eh = M['al']+M['ka']+M['da'], M['ga']+M['dy'], M['de']+M['eta']; Nq = lambda q: (eh-q)*(rh-q)*(ro-q)-M['de']*(M['ka']*(ro-q)+M['al']*M['ga'])
print('exact: f1 between 56.6 and 56.7:', D(Q(566, 10)) > 0 > D(Q(567, 10)), '; l1 < 0.00101:', Nq(Q(101, 100000)) < 0, '; so (M) fails; (I1) holds:', M['ka']*(rh-ro) <= M['al']*M['ga'])
def x0(c): return c['mu']*(c['de']+c['mu']+c['eta'])/((c['mu']+c['nu'])*(c['de']+c['mu']+c['eta'])-c['de']*c['nu'])
r = lambda c: c['al']+c['ka']+c['mu']+c['da']; R2 = x0(M)*x0(C)*Q(N['WMC'])*Q(N['WCM']).limit_denominator(10**6)/(r(M)*r(C)); print('exact: R0^2 =', float(R2), ' R0 =', float(R2)**.5, ' R0 > 1:', R2 > 1)
R = Ring(N['M'], N['C'], N['WMC'], N['WCM'], n)
print('equilibrium: pressure on M %.6g, on C %.6g, size of M %.6g' % (R.FM, R.FC, R.S))
X = np.log(np.r_[(st['Mx']+st['Ma']+st['My']+st['Mz'])/R.S, st['Cx']/R.xC]); T = float(st['T'])
rng = np.random.default_rng(1); X += rng.normal(0, 1e-3, X.shape)                    # disturb the start on purpose
X, T, Mat, V, Rot, k = R.slownewton(X, T); A = np.linalg.inv(Mat)
ev = np.linalg.eigvals(Rot.T@V); ev = ev[np.argsort(-abs(ev))]; print('slow model: multipliers of one step (moved back by one pair), largest:', np.round(ev[:6], 5), ' |A| = %.0f' % np.abs(A).sum(1).max())
t0 = time.time(); u, T, res = R.newton(R.start(X), T, A, k, 1e-9)
for tol in (1e-10, 1e-11): u2, T2, res = R.newton(u, T, A, k, tol, it=4, goal=2e-10); print('tolerance %g: T %.10f, start changes by %.1e, residual %.1e' % (tol, T2, np.abs(u2/u-1).max(), res)); u, T = u2, T2
a = u.reshape(6, n)[1]; print('infected / equilibrium in M: %.4f .. %.4f' % (a.min(), a.max()), ' size %.4f .. %.4f' % (u[:n].min(), u[:n].max()), 'seconds %.0f' % (time.time()-t0))
z = (st['Ma']/R.a); s0 = np.interp(0, [0], [0]); print("author's wave: infected %.4f .. %.4f" % (z.min(), z.max()))
np.savez('wave600.npz', u=u, T=T)
