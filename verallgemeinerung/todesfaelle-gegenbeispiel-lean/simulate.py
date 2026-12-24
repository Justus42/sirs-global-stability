"""Floating point only, no proof: the true model in the coordinates of BEWEIS.md, started on the wave of the
limit model. After the time tau the state should be the start moved by one pair, up to O(1/K).
usage: python3 simulate.py K [K ...]"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse import lil_matrix
n, m, c, tau = 200, 399/2000, 2847/10**6, 1.0000468
X0 = np.load('../ohne-ordnung/grenzuebergang/wave_start.npy')[:2*n].reshape(2, n)
prev = lambda q: np.roll(q, 1)                       # value at the preceding pair

def field(K, z, full=False):
    v, P, Y, G, Z = z.reshape(5, n)
    phi = prev(P*v + G/K)
    q = (v + Y/K)/phi; u = q + Z/K; p = q - Z/(K*(K-1))
    W = Y - phi*Z/(K-1)
    size = v + (q - v)/K
    H = m*(1-u) + (1-size)/K - (1-1/K)*W
    f = c*(1-P*v) + (1-P)/K
    return np.concatenate([W, f, K*(K*phi*H - W - prev(G)*q), K*(-G - v*f - P*W),
                           K*(-(K**4+K**2-1)*Z + (K**2-1)*(K-1)*(v-p) - K*H)])

S = lil_matrix((5*n, 5*n))
for j in range(n):
    for a in range(5):
        for b in range(5):
            S[a*n+j, b*n+j] = 1; S[a*n+j, b*n+(j-1) % n] = 1
for K in map(float, sys.argv[1:]):
    v, P = np.exp(X0[0]), np.exp(X0[1])
    q = v/prev(P*v); Y = m*(1-q)
    z0 = np.concatenate([v, P, Y, -P*Y, 0*v])
    s = solve_ivp(lambda t, z: tau*field(K, z), (0, 1), z0, method='BDF', rtol=1e-9, atol=1e-11,
                  jac_sparsity=S.tocsr())
    z1 = s.y[:, -1].reshape(5, n)
    d = max(abs(np.log(z1[0]/prev(v))).max(), 20*abs(np.log(z1[1]/prev(P))).max())
    no = abs(np.log(z1[0]/v)).max()
    print(f'K = {K:.0e}: distance to the start moved by one pair {d:.2e} (times K: {d*K:.1f}); '
          f'control without moving {no:.2e}; max |Y|, |G|, |Z|: '
          + ', '.join(f'{abs(s.y[a*n:(a+1)*n]).max():.2g}' for a in (2, 3, 4)), flush=True)
