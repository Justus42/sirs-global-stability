"""V' from Satz 1 and Satz 3 at random states, computed from the model. Own code, not the author's.

New compared with the author's check.py:
  - mixed networks: closed cities, open cities with (K) (function of the Hauptsatz), open cities with (B)
  - four kinds of g_ij per pair, among them min(y, c) with its kink exactly at y_j*
  - xi is an independent vector, not computed from the state, so omega != 0; the claim is V' <= sum c theta
  - no city is left out because (2) is nearly singular
usage: pointwise.py {zero|three} seconds [control]
controls: zero -> S scaled by 0.1;  noU -> U left out;  noB -> (B) violated by a factor 2 to 20"""
import sys, time
import numpy as np
from scipy.optimize import brentq
mode, seconds, control = sys.argv[1], float(sys.argv[2]), (sys.argv[3] if len(sys.argv) > 3 else '')
rng = np.random.default_rng(102)
h = lambda q: q - 1 - np.log(q)
ln = lambda s, n=None: np.exp(s*rng.normal(size=n))


class City:
    def __init__(s, q, closed):
        s.mS, s.mI, s.mR, s.g, s.d, s.nu = q; s.closed = closed
        s.a, s.r, s.e = s.mS + s.nu, s.g + s.mI, s.d + s.mR
        a, r, e, g, d, nu = s.a, s.r, s.e, s.g, s.d, s.nu
        if closed:
            s.x0, s.T, s.eps = d/(d + nu), (g + d)/(d + nu), 0.
            s.C = np.array([[-(g + d), -1], [d + nu, 1]]); s.dc = np.array([g*(d + nu), g + d + nu])
            s.S = np.array([[g*(d + nu) + (g + d)*(g + d + nu), g + d], [g + d, 1]])/2
            s.Q = np.array([(g + d)*g*(d + nu), nu])
        else:
            L, M, k = d*s.mI + g*s.mR + s.mI*s.mR, s.mS*e + nu*s.mR, r + e
            B = e*M + a*r*r + g*d*(r + a + e); w = r*r + e*e + 2*g*d
            s.L, s.M, s.x0, s.T = L, M, s.mS*e/M, L/M
            s.eps = min(a, r*M/L, B/w) if mode == 'three' else 0.
            c = np.array([r*M, M + r*(a + e), r + a + e]); s.dc = c
            s.C = np.array([[-L, -k, -1], [M, a + e, 1]])
            S = np.array([[c[1]*L + c[0]*k, c[2]*L + c[0], L], [c[2]*L + c[0], c[2]*k + c[1] - L, k], [L, k, 1]])/2
            s.S = S - s.eps*np.array([[k*L, L, 0], [L, k, 0], [0, 0, 0]])
            s.Q = np.array([r*L*M - s.eps*L*L, B - s.eps*w, a - s.eps])

    def eq(s, X):
        s.X = X; s.Y = (s.x0 - X)/s.T; s.Z = 1 - X - s.Y if s.closed else (s.g*s.Y + s.nu*X)/s.e
        s.J = s.r*s.Y; s.F = s.J/X; s.P = s.mS/(s.a*X) if not s.closed else 0

    def ratio(s, X):                                             # F* divided by its bound in (B)
        F = s.r*(s.x0 - X)/s.T/X; P = s.mS/(s.a*X)
        return F/(min(s.eps*(1 + P), 2*(s.eps - s.a + s.a*P)) if P >= 1 else 2*s.eps*P)

    def K_ok(s):
        b = s.r - s.e; tau = (b + np.sqrt(b*b + 4*s.g*s.d))/(2*s.g); s.tau = tau
        return (s.g - s.nu)*tau <= s.g - s.nu + s.mI - s.mS

    def haupt(s):                                                # weights t, w, kappa of the Hauptsatz
        g, d, nu, r, e, a, X, Z = s.g, s.d, s.nu, s.r, s.e, s.a, s.X, s.Z; D = d*Z
        if s.closed: s.t, s.w, s.k = 1, 1, (D/g if nu < g else d/(d + g)); return
        if nu >= g: s.t, s.w, s.k = s.tau, d*g/(s.L), d/(e + s.tau*g); return
        c = (r - a)/(g - nu); rho = lambda t: r - t*g; f = lambda t: t*e - d - t*rho(t)
        H = lambda t: f(t)*Z - (1 - nu/g)*rho(t)*X
        if H(c) >= 0: s.t = brentq(H, 0, c, xtol=1e-15*c, rtol=1e-14); P = X + s.Y + s.t*Z; s.w = D/(rho(s.t)*P)
        else: s.t = c; P = X + s.Y + c*Z; s.w = (g - nu)*X/(g*P)*D/(f(c)*Z)
        s.k = D/(g*P)


def make(kind):
    while True:
        q = ln(rng.choice([.5, 1.5, 2.5]), 6); q[5] *= rng.random() < .65
        if kind == 'closed': q[:3] = 0
        s = City(q, kind == 'closed'); s.kind = kind
        if mode == 'zero': return s
        if kind == 'K':
            if not s.K_ok(): continue
            if s.mS <= min(s.mI, s.mR) and rng.random() < .8: continue             # prefer broken order
        X = s.x0*(rng.random() if rng.random() < .6 else 1 - rng.random()**3)
        if kind == 'B':
            if control == 'noB':
                target = np.exp(rng.uniform(np.log(2), np.log(20)))
            else: target = rng.choice([.999, .9, rng.random()])
            lo = 1e-9*s.x0; fun = lambda X: s.ratio(X) - target
            if fun(lo) <= 0:
                if control == 'noB': continue
            else: X = brentq(fun, lo, s.x0, xtol=1e-14*s.x0)
            if control != 'noB' and s.ratio(X) >= 1: continue
        s.eq(X)
        if s.Y <= 0 or s.Z <= 0: continue
        return s


G = [lambda y, c: y, lambda y, c: y/(1 + c*y), lambda y, c: -np.expm1(-c*y)/c, lambda y, c: np.minimum(y, 1/c)]
t0 = time.time(); nets = bad = states = 0; worst = -9; cnt = {}; stats = [0, 0, 0]
while time.time() - t0 < seconds:
    n = rng.integers(1, 6)
    kinds = [rng.choice(['closed', 'open'] if mode == 'zero' else ['closed', 'K', 'B']) for _ in range(n)]
    if control in ('noU', 'noB'): kinds = ['B']*n
    cs = [make(k) for k in kinds]; key = '+'.join(sorted(set(kinds))); cnt[key] = cnt.get(key, 0) + 1
    W = ln(1.5, (n, n)); mask = rng.random((n, n)) < .5
    for i in range(n): mask[i, (i + 1) % n] = True                                   # ring keeps W irreducible
    W *= mask; kind = rng.integers(0, 4, (n, n)); X0 = np.array([c.x0 for c in cs]); r = np.array([c.r for c in cs])
    if mode == 'zero':
        N = X0[:, None]*W/r; W *= (1 if rng.random() < .6 else rng.random())/abs(np.linalg.eigvals(N)).max()
        N = X0[:, None]*W/r; ev, U = np.linalg.eig(N.T); c = abs(U[:, ev.real.argmax()].real)
        for s in cs: s.X, s.Y, s.J = s.x0, 0., 0.; s.Z = 1 - s.x0 if s.closed else s.nu*s.x0/s.e
        sat = ln(1.5, (n, n))
    else:
        Y = np.array([s.Y for s in cs]); sat = np.where(rng.random((n, n)) < .5, 1, ln(1, (n, n)))/Y   # kink at y_j* half the time
        gs = np.array([[G[kind[i, j]](Y[j], sat[i, j]) for j in range(n)] for i in range(n)])
        for i, s in enumerate(cs): W[i] *= s.F/(W[i] @ gs[i])
        L = np.array([s.X for s in cs])[:, None]*W*gs; A = L/L.sum(1)[:, None]
        m = abs(np.linalg.svd(A.T - np.eye(n))[2][-1]); c = m/L.sum(1)
        for s in cs:
            if s.kind != 'B': s.haupt()
    m = 3000; sc = rng.choice([.03, .3, 1, 3], size=(m, 1)); x, y, z = np.empty((3, m, n))
    for i, s in enumerate(cs):
        x[:, i] = s.X*np.exp(sc[:, 0]*rng.normal(size=m)); yref = s.Y if mode == 'three' else s.x0/s.T
        y[:, i] = yref*np.exp(sc[:, 0]*rng.normal(size=m))*np.where(rng.random(m) < .25, 10.**rng.uniform(-9, 0, m), 1)
        z[:, i] = (s.Z if s.Z > 0 else s.g*s.x0/s.T/s.e)*np.exp(sc[:, 0]*rng.normal(size=m))
        if s.closed: S = x[:, i] + y[:, i] + z[:, i]; x[:, i] /= S; y[:, i] /= S; z[:, i] /= S
        if mode == 'zero': e0 = rng.random(m); x[e0 < .05, i] = 0 if not s.closed else x[e0 < .05, i]   # boundary x = 0
    F = sum(W[:, j]*np.stack([G[kind[i, j]](y[:, j], sat[i, j]) for i in range(n)], 1) for j in range(n)); J = x*F
    T = []
    for i, s in enumerate(cs):
        xi, yi, zi, Ji = x[:, i], y[:, i], z[:, i], J[:, i]
        dx = s.mS*(1 - xi) - s.nu*xi + s.d*zi - Ji; dy = Ji - s.r*yi; dz = s.g*yi + s.nu*xi - s.e*zi
        X, Y, Z = s.X, s.Y, s.Z
        if mode == 'three': T.append(c[i]*(1 - Y/yi)*dy)
        else: T.append(c[i]*dy)
        if mode == 'three' and s.kind != 'B':
            P, Ps = xi + yi + s.t*zi, X + Y + s.t*Z
            T += [c[i]*(1 - X/xi)*dx, c[i]*s.k*(1 - Z/zi)*dz] + ([] if s.closed else [c[i]*s.w*(1 - Ps/P)*(dx + dy + s.t*dz)]); continue
        # S(xi): xi near the value belonging to the state (least squares) or far away
        dim = len(s.dc); Jt = Ji - s.J; dev = np.stack([xi - X, yi - Y], 1)
        C = s.C if s.closed else np.vstack([s.C, [s.g*s.a - s.nu*s.r, s.g - s.nu, 0]])
        full = dev if s.closed else np.column_stack([dev, zi - Z])
        q = np.linalg.lstsq(C, full.T, rcond=1e-12)[0].T; q = q*(1 + rng.choice([0, 1e-3, .3, 3], size=(m, 1))*rng.normal(size=q.shape))
        dq = np.column_stack([q[:, 1:], Jt - q @ s.dc]); dS = 2*np.einsum('ki,ij,kj->k', q, s.S, dq)/X
        om = dev[:, 0] - q @ s.C[0]; th = (Jt*om + 2*s.eps*dev[:, 0]*om - s.eps*om**2)/X
        T += [c[i]*dS*(.1 if control == 'zero' else 1), -c[i]*th]
        if mode == 'three':
            p = xi/X; T.append(-c[i]*np.where(p < s.P, (p - 1)**2/p, 0)*dx*(control != 'noU'))
            stats[0] += 1; stats[1] += s.P < 1; stats[2] += s.mS > min(s.mI, s.mR)
    T = np.array(T); rel = T.sum(0)/abs(T).sum(0); nets += 1; states += m; worst = max(worst, rel.max()); bad += rel.max() > 1e-9
print(f"{mode} {control or 'claim'}: {nets} networks, {states} states, networks with V' - sum c theta > 0 (rel. 1e-9): {bad}, largest relative value {worst:.1e}")
print('  networks by city types:', cnt)
if mode == 'three': print(f'  (B) cities: {stats[0]}, with P < 1: {stats[1]}, with muS > min(muI, muR): {stats[2]}')
