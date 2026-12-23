"""Exact check (rational numbers, no rounding) that the rate table of BEWEIS.md gives the model of
lean/SIRS/Unified/Statement.lean, and that equations (2.1) to (2.9) follow from it.

The field is typed in from Statement.lean in x, y, z with explicit W; nothing is taken from identities.py.
States are random rational numbers on a ring of n pairs. Every line must print True."""
from fractions import Fraction as Q
import random
random.seed(140)

def network(n, K, m, c):
    F = K**2/(2*m)
    M = dict(muS=K, ga=K - m/K, muI=m/K, de=K*(K**2 - 2*m)/(K**2 - m), muR=K*m/(K**2 - m), x=K/(K + 1), F=F)
    C = dict(muS=1/K, ga=K/2, muI=K/2, de=2*K/(c*K + 1), muR=K*(c*K - 1)/(c*K + 1), x=1/(1 + c*K), F=c + 1/K)
    for t in (M, C):
        t['y'] = t['x']*t['F']/K; t['z'] = t['ga']*t['y']/K
    cities = [M]*n + [C]*n                                   # M_0..M_{n-1}, C_0..C_{n-1}
    W = {}
    for j in range(n):
        W[j, n + (j - 1) % n] = M['F']/C['y']; W[n + j, j] = C['F']/M['y']
    return cities, W, M, C

def field(cities, W, x, y, z):                               # Statement.lean: nu = 0, g i j y = y
    N = len(cities); inf = [Q(0)]*N
    for (i, j), w in W.items(): inf[i] += x[i]*w*y[j]
    return ([r['muS']*(1 - x[i]) - 0*x[i] + r['de']*z[i] - inf[i] for i, r in enumerate(cities)],
            [inf[i] - (r['ga'] + r['muI'])*y[i] for i, r in enumerate(cities)],
            [r['ga']*y[i] + 0*x[i] - (r['de'] + r['muR'])*z[i] for i, r in enumerate(cities)])

n = 5; m, c = Q(399, 2000), Q(2847, 10**6)
for K in (Q(10)**32, Q(10)**40, Q(10)**32*7/3):
    cities, W, M, C = network(n, K, m, c); eps = 1/K; F = K**2/(2*m)
    out = {}
    out['all rates positive'] = all(t[r] > 0 for t in (M, C) for r in ('muS', 'ga', 'muI', 'de', 'muR')) and all(w > 0 for w in W.values())
    seen, todo = {0}, [0]                                    # one directed cycle through all cities
    while todo:
        i = todo.pop()
        for (a, b) in W:
            if a == i and b not in seen: seen.add(b); todo.append(b)
    out['irreducible'] = len(seen) == 2*n and len(W) == 2*n
    e = [[t[k] for t in cities] for k in 'xyz']
    out['equilibrium'] = all(v == 0 for part in field(cities, W, *e) for v in part)
    # W is one cycle, nu = 0 gives x0 = 1, so R0^(2n) = product of W_ij/(ga_j + muI_j)
    prod = Q(1)
    for (i, j), w in W.items(): prod *= w/(cities[j]['ga'] + cities[j]['muI'])
    out['R0^2 = 1/(x*_M x*_C) > 1'] = prod == (1/(M['x']*C['x']))**n and prod > 1
    # no conflict with the verified theorem: city M must violate (Z) and (B) of lean/SIRS/Unordered/Statement.lean.
    # Here r = e = K, so tau^2 = de/ga, and (Z) says K <= 2(K - ga*tau), i.e. ga*de <= K^2/4.
    # (B) needs F < margin*(1 + p) with margin <= muS and p = 1/x*.
    out['M violates (Z)'] = M['ga']*M['de'] > K**2/4
    out['M violates (B)'] = 1/M['x'] >= 1 and M['F'] >= M['muS']*(1 + 1/M['x'])
    good = {k: True for k in ('2.1', '2.2', '2.3', '2.4', '2.5', '2.6', '2.7', '2.8', '2.9')}
    for _ in range(20):
        rnd = lambda lo, hi: [Q(random.randint(lo*1000, hi*1000), 1000) for _ in range(n)]
        p, v, u, P, V, U = [[Q(1, 10) + a for a in rnd(0, 3)] for _ in range(6)]
        S = [[a*b for a, b in zip(q, r)] for q, r in zip((p + P, v + V, u + U), e)]
        d = [[a/b for a, b in zip(q, r)] for q, r in zip(field(cities, W, *S), e)]
        dp, dP, dv, dV, du, dU = d[0][:n], d[0][n:], d[1][:n], d[1][n:], d[2][:n], d[2][n:]
        for j in range(n):
            i = (j - 1) % n; ph, dph = V[i], dV[i]
            y, w, g, k = p[j]*ph - u[j], v[j] - u[j], V[j] - P[j]*v[j], U[j] - V[j]; g_ = V[i] - P[i]*v[i]
            fP = c*(1 - P[j]*v[j]) + eps*(1 - P[j] - P[j]*v[j] + U[j])
            zet = lambda q: m*eps*p[q] + v[q]/2 + (Q(1, 2) - m*eps**2)*u[q]
            z, z_ = zet(j), zet(i); dz = m*eps*dp[j] + dv[j]/2 + (Q(1, 2) - m*eps**2)*du[j]
            chk = {'2.1': dp[j]*ph + p[j]*dph - du[j] == -F*ph*y + K*(ph - y - u[j]) + ph*(1 - u[j]) - K*p[j]*g_ - K*w,
                   '2.2': dv[j] - du[j] == -2*K*w + K*y,
                   '2.3': dV[j] - dP[j]*v[j] - P[j]*dv[j] == -K*g - v[j]*fP - P[j]*K*(y - w),
                   '2.4': dU[j] - dV[j] == -K*k + K*g, '2.5': dP[j] == fP,
                   '2.6': dz == m*(1 - p[j]) + m*eps*(1 - v[j]),
                   '2.7': z - u[j] == m*eps*p[j] + w/2 - m*eps**2*u[j] and z - v[j] == m*eps*p[j] - w/2 - m*eps**2*u[j],
                   '2.8': dz == m*(1 - z/(P[i]*z_)) + m*(z/(P[i]*z_) - p[j]) + m*eps*(1 - v[j]),
                   '2.9': dP[j] == c*(1 - P[j]*z) + c*P[j]*(z - v[j]) + eps*(1 - P[j] - P[j]*v[j] + U[j])}
            for a in chk: good[a] &= chk[a]
    out.update({f'({a})': b for a, b in good.items()})
    print(f'K = {float(K):.3g}:', ' '.join(f'{a}: {b};' for a, b in out.items()))
# control: a wrong rate must be noticed
cities, W, M, C = network(n, Q(10)**32, m, c); bad = dict(C); bad['de'] = 2*bad['de']; cities = cities[:n] + [bad]*n
print('control, delta of C doubled, equilibrium still a zero (must be False):',
      all(v == 0 for part in field(cities, W, *[[t[k] for t in cities] for k in 'xyz']) for v in part))
