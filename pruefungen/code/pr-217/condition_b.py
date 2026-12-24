"""How often does (B) itself fail among networks with (A)? The text counts only the weaker form (b). Floating point.

Infection only at home, equal gamma = 1 and delta, y* prescribed, long stays (mean stay at least 100 infection periods).
Also one explicit network, exact.
"""
import numpy as np
from fractions import Fraction as Q
from examples_exact import solve
rng = np.random.default_rng(5)
for top in (6, 20):
    cnt = np.zeros(4, int)
    for rep in range(400):
        n = rng.integers(2, 8); B = 5000; I = np.eye(n)
        d = 1/np.exp(rng.uniform(np.log(25), np.log(500), B)); m = np.exp(rng.uniform(np.log(1e-4), np.log(1e-2), B))
        C = np.exp(rng.normal(0, 1.5, (B, n, n)))*(1 - I); C /= C.sum(2, keepdims=True)
        out = m[:, None]*np.exp(-rng.uniform(0, 2, (B, n))); P = C*out[:, :, None] - out[:, :, None]*I
        beta = np.exp(rng.uniform(0, np.log(top), (B, n))); y = np.maximum(1 - 1/beta, 1e-4)*(d/(1 + d))[:, None]
        z = np.linalg.solve(d[:, None, None]*I - P, y[:, :, None])[:, :, 0]; x = 1 - y - z
        beta = (y - np.einsum('bij,bj->bi', P, y))/(x*y)
        ok = (x.min(1) > 0) & (beta.min(1) > 0) & (beta.max(1) <= top)
        A = ok & ((beta*(1 - z)).min(1) >= 1)
        lhs = (z.max(1)[:, None]/z)*(out + beta*y)      # largest k_j/k_i, irrelevant pairs have P_ji > 0 here
        Bc = (lhs <= 1 + d[:, None] + out).all(1)
        c = np.abs(np.linalg.svd(np.swapaxes((beta*x)[:, :, None]*I - I + P, 1, 2))[2][:, -1, :])
        b = (np.einsum('bi,bij->bj', c*z, P) <= c*z*(1 + d)[:, None]).all(1)
        cnt += [ok.sum(), A.sum(), (A & ~Bc).sum(), (A & ~b).sum()]
    print(f'beta <= {top}, stay >= 100: {cnt[0]} networks, (A) {cnt[1]}, of these (B) fails {cnt[2]} ({cnt[2]/cnt[1]:.2%}), (b) fails {cnt[3]} ({cnt[3]/cnt[1]:.2%})')
# exact: two equal cities, stay 1000 infection periods, immunity 25, own R about 1.3 and 30
m, d, y = Q(1, 1000), Q(1, 25), [Q(9, 1000), Q(37, 1000)]
P = [[-m, m], [m, -m]]; z = solve([[d + m, -m], [-m, d + m]], y); x = [1 - y[i] - z[i] for i in (0, 1)]
b = [(y[i] - sum(P[i][j]*y[j] for j in (0, 1)))/(x[i]*y[i]) for i in (0, 1)]
print('exact network: beta =', [round(float(v), 3) for v in b], '(A):', all(b[i]*(1 - z[i]) >= 1 for i in (0, 1)),
      '| (B), left/right side:', [(round(float(z[1 - i]/z[i]*(m + b[i]*y[i])), 3), float(1 + d + m)) for i in (0, 1)])
