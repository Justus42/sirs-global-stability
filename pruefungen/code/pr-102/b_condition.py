"""Condition (B): is b(p) > 0 for all p > 0? Checked with the original h(p), not with the two bounds. Then the two corollaries.
Control: with F* above 2 b(1)-limit the minimum of b must be negative."""
import numpy as np
rng = np.random.default_rng(7); N = 200000
a = 10**rng.uniform(-3, 3, N); eps = a*np.where(rng.random(N) < .3, 1, 10**rng.uniform(-3, 0, N)); P = 10**rng.uniform(-3, 3, N)
lim = np.where(P >= 1, np.minimum(eps*(1 + P), 2*(eps - a + a*P)), 2*eps*P)
s = np.r_[-np.geomspace(1e-3, 14, 60)[::-1], 0, np.geomspace(1e-3, 14, 60)]               # ln p


def minb(F):
    out = np.full(N, np.inf)
    for t in list(s) + ['P', 'P1']:
        lp = np.log(P)*(1 if t == 'P' else .999) if isinstance(t, str) else np.full(N, t); p = np.exp(lp)
        q = np.where(abs(lp) < 1e-2, .5 - (p - 1)/3 + (p - 1)**2/4 - (p - 1)**3/5, (p - 1 - lp)/np.where(abs(lp) < 1e-12, 1, p - 1)**2)
        out = np.minimum(out, (eps + np.maximum(0, a*P/p - a) - F*q)/(eps + F*q))
    return out


m = minb(lim*(1 - 1e-9)); print(f'(B) up to its limit: {N} cases, min b < -1e-7: {(m < -1e-7).sum()}, smallest relative value {m.min():.1e}, P < 1: {(P < 1).sum()}')
m = minb(2.02*(eps + np.maximum(0, a*P - a))); print(f'control F* = 2.02 (eps + max(0, aP - a)): min b < 0 in {(m < 0).sum()} of {N}')
# corollary near the threshold: sum c r y*^2 <= ((R0-1)/theta)^2 sum c r, and (B) holds there; W1 scaled so that rho(x0 W1/r) = 1
bad = badB = 0; T = 4000; Rs = []
for _ in range(T):
    n = rng.integers(1, 5); q = 10**rng.uniform(-1, 1, (n, 6)); q[:, 5] *= rng.random(n) < .6; mS, mI, mR, g, d, nu = q.T
    a, r, e = mS + nu, g + mI, d + mR; L, M = d*mI + g*mR + mI*mR, mS*e + nu*mR; x0, t = mS*e/M, L/M
    B = e*M + a*r*r + g*d*(r + a + e); eps = np.minimum(np.minimum(a, r*M/L), B/(r*r + e*e + 2*g*d))
    W = np.exp(1.5*rng.normal(size=(n, n))); W /= abs(np.linalg.eigvals(x0[:, None]*W/r)).max()
    ev, U = np.linalg.eig((x0[:, None]*W/r).T); c = abs(U[:, ev.real.argmax()].real); th = (t/x0).min(); C = rng.random((n, n))*3
    fmax = 2*eps*np.minimum(1, M/(a*e))
    # smallest R0 - 1 for which the text's estimate guarantees (B): y_i <= (R0-1)/theta sqrt(sum cr/(c_i r_i)), F <= r y/(x0 - T y)
    k = np.sqrt((c*r).sum()/(c*r))/th; dR = (fmax*x0/(r + t*fmax)/k).min(); R0 = 1 + dR*(1 - 1e-6); Rs.append(dR)
    y = .99*x0/t
    for _ in range(300): F = R0*(W*(y/(1 + C*y))).sum(1); y = x0*F/(r + t*F)
    A = R0*W; G = lambda y: x0*(A*(y/(1 + C*y))).sum(1) - (r + t*(A*(y/(1 + C*y))).sum(1))*y
    F = r*y/(x0 - t*y); bad += (c*r*y*y).sum() > ((R0 - 1)/th)**2*(c*r).sum()*(1 + 1e-9) and abs(G(y)).max() < 1e-12
    badB += np.any(F >= fmax) and abs(G(y)).max() < 1e-12
print(f'near the threshold: {T} networks at the largest R0 the estimate allows (R0 - 1 from {min(Rs):.1e} to {max(Rs):.1e}): estimate violated {bad}, (B) violated {badB}')
W1 = np.array([[1.]]); print('W = R0 W1 with rho(W1) = 1, one city x0 = 1, r = gamma + muI = 2: threshold number is', (1.2*W1/2).item(), 'and not 1.2')
