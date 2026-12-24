"""Floating point, no proof. The full model with both infectious stages, variables (size, a, y, z) in M and (x, a, y) in C, all divided
by the equilibrium; own right-hand side, Radau. After time tau: distance to the start moved by one pair, in ln v and 20 ln P."""
import sys, numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse import lil_matrix
n, m, c, tau = 200, .1995, .002847, 1.0000468
X0 = np.load(sys.argv[1])[:2*n].reshape(2, n); prev = lambda q: np.roll(q, 1)
def rhs(K, w, split):
    s, a, y, z, P, A, Yc = w.reshape(7, n)           # a, y in units of b*
    v = a + y; V = A + Yc; ph = prev(V)
    p = (s - (1-1/K)*v - z/K**2)*K**2/(K-1)          # x/x*
    e = (K-1)*(K**4+K**2-1); ka = K-1/K
    return np.concatenate([(1-s)/K + m*(1-z), K*p*ph - (K+1)*a, a - K*y,
        ka*K*(K-1)*v + K**4*(K-1)*p - e*z, (1-P)/K + c*(1-P*v), K*P*v - (K+1)*A, A - K*Yc])
J = lil_matrix((7*n, 7*n))
for j in range(n):
    for a in range(7):
        for b in range(7): J[a*n+j, b*n+j] = 1; J[a*n+j, b*n+(j-1) % n] = 1
for K in map(float, sys.argv[2:]):
    v, P = np.exp(X0[0]), np.exp(X0[1]); q = v/prev(P*v)
    w0 = np.concatenate([(1-1/K)*v+q/K, v, 0*v, q, P, P*v, 0*v])
    r = solve_ivp(lambda t, w: rhs(K, w, 0), (0, tau), w0, method='BDF', rtol=1e-8, atol=1e-11, jac_sparsity=J.tocsr())
    s, a, y, z, P1, A, Yc = r.y[:, -1].reshape(7, n); v1 = a+y
    d = max(abs(np.log(v1/prev(v))).max(), 20*abs(np.log(P1/prev(P))).max())
    print(f'K={K:.0e} {r.status} moved: {d:.3e} (K*d = {K*d:.1f}), not moved: {abs(np.log(v1/v)).max():.2f}', flush=True)
