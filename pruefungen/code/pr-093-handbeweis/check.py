"""Independent check of verallgemeinerung/hauptsatz/SATZ.md at commit 27a0d91.

Written by the reviewer from the text alone; shares no code with check_v.py.
Part "symbolic" is exact (sympy). The other parts are floating point: a hint, not a proof.
"""
import sys

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

rng = np.random.default_rng(20261222)


def zero(name, expr):
    assert sp.simplify(sp.expand_log(sp.expand(expr), force=True)) == 0, name
    print("exact ok:", name)


def symbolic():
    x, y, z, xs, ys, zs, g, d, n, mS, mI, mR, t, w, kap, F, Fs = sp.symbols(
        "x y z xs ys zs gamma delta nu muS muI muR t w kappa F Fs", positive=True)
    h = lambda q: q - 1 - sp.log(q)
    a, r, e = mS + n, g + mI, d + mR
    al, rho = a - t*n, r - t*g
    f = t*e - d - t*rho
    dx = mS*(1 - x) - n*x + d*z - x*F
    dy = x*F - r*y
    dz = g*y + n*x - e*z
    P, Ps = x + y + t*z, xs + ys + t*zs
    zero("P'", dx + dy + t*dz - (mS - rho*P - (al - rho)*x - f*z))
    # equilibrium relations: solve for muS and gamma-balance through ys and F*
    D, J = d*zs, r*ys
    E = J*sp.log(x/xs) - (1 - xs/x)*(mS + d*z - a*x) - w*(1 - Ps/P)*(dx + dy + t*dz) - kap*(1 - zs/z)*dz
    p, u, pi = x/xs, z/zs, P/Ps
    xi = (g - n)*xs/(g*Ps)
    k, R, chi = kap*g*Ps/D, w*rho*Ps/D, w*f*zs/D
    lam1, A, B = w*(al - rho)*xs/D, a*xs/D, mS/D
    rhs = (sp.log(p) - u + u/p + R*(pi - 1)**2/pi + (1 - 1/pi)*(chi*(u - 1) + lam1*(p - 1))
           + k*(1 - 1/u)*((1 - xi)*u - pi + xi*p) + A*h(p) + B*h(1/p))
    # z' = 0 gives n, x'+y' = 0 gives mS + D = J + a xs, i.e. mI
    sol_n = (e*zs - g*ys)/xs
    diff = (E/D - rhs)
    sol_mI = sp.solve(sp.Eq(mS + D, (g + mI)*ys + (mS + n)*xs), mI)[0]
    diff = diff.subs(mI, sol_mI).subs(n, sol_n)
    diff = sp.expand_log(diff, force=True)
    L = sp.Symbol("L")
    diff = diff.subs(sp.log(x), L + sp.log(xs))
    assert sp.simplify(diff) == 0
    print("exact ok: formula (1)")

    b, q, c, s = sp.symbols("b q c s", positive=True)
    pi, u = sp.symbols("pi_ u", positive=True)
    p = pi*b**2
    left2 = lambda c, pi, p: (sp.log(p) - u + u/p + (pi-1)**2/pi + c*(1-1/pi)*(u-p)
                              + (1-1/u)*((1-c)*u - pi + c*p))
    zero("formula (2)", left2(c, pi, p) - (h(1/pi) + 2*h(1/b) + c*(1-b)**2 + (pi-c*p)*(u-pi*b)**2/(u*pi**2*b**2)))
    p1 = b**2
    zero("closed, nu<gamma", sp.log(p1) - u + u/p1 + (1-1/u)*((1-c)*u - 1 + c*p1)
         - (2*h(1/b) + c*(1-b)**2 + (1-c*p1)*(u-b)**2/(u*b**2)))
    A = sp.Symbol("A", positive=True)
    zero("closed, nu>=gamma", sp.log(p1) - u + u/p1 + (1-1/u)*(u - (1-s) - s*p1) + A*h(p1)
         - ((1-s)*(2*h(1/b) + (u-b)**2/(u*b**2)) + s*(u-p1)**2/(u*p1) + (A-s)*h(p1)))
    l = sp.Symbol("l", positive=True)
    zero("case I", sp.log(p) - u + u/p + (1-s)*(pi-1)**2/pi - l*(1-1/pi)*(p-1) + (1-1/u)*(u-(1-s)*pi-s*p) + A*h(p)
         - ((1-s-l)*h(1/pi) + 2*(1-s)*h(1/b) + l*h(b**2) + (A-s-l)*h(p) + s*(u-p)**2/(u*p)
            + (1-s)*(u-pi*b)**2/(u*pi*b**2)))
    C = (2*h(1/pi) + h(pi*b**2) + 2*h(1/b) + (1-b)**2 - h(b**2)).subs(pi, q/b)
    zero("C", C - (b*(q**2-2*q+2)/q + 2/b + sp.log(b) + sp.log(q) - 3))
    zero("C bound", C - (b/q + 1/b + sp.log(q) - 2) - (b*(q-1)**2/q + h(1/b)))


def h(q):
    return q - 1 - np.log(q)


def tau(g, r, e, d):
    B = r - e
    return (B + np.sqrt(B*B + 4*g*d))/(2*g)


def draw(kind):
    """Rates g, d, n, mS, mI, mR of one city."""
    while True:
        g, d, n, mS, mI, mR = np.exp(rng.uniform(-3, 3, 6))
        if rng.random() < .15:
            n = 0.
        if kind == "closed":
            return g, d, (g if rng.random() < .1 else n), 0., 0., 0.
        if kind == "assumption2":
            mI += mS
            mR = mS + rng.random()*(mI-mS) if n > g else mS + mR*rng.choice([0, 1])
            return g, d, n, mS, mI, mR
        if kind == "IIc":
            if n >= g:
                continue
            c = (g + mI - mS - n)/(g - n)
            if c <= 0:
                continue
            mR = d/c + mS + n - c*n - d
            if mR <= 0:
                continue
            return g, d, n, mS, mI, mR
        a, r, e = mS + n, g + mI, d + mR
        if (g-n)*tau(g, r, e, d) <= g - n + mI - mS:   # condition (K) only
            return g, d, n, mS, mI, mR


def x0T(q):
    g, d, n, mS, mI, mR = q
    if mS == 0:
        return d/(d+n), (g+d)/(d+n)
    a, r, e = mS + n, g + mI, d + mR
    return mS*e/(mS*e + n*mR), (e*r - d*g)/(a*e - d*n)


def weights(q, xs, ys, zs):
    g, d, n, mS, mI, mR = q
    a, r, e, D = mS + n, g + mI, d + mR, d*zs
    if mS == 0:
        return "closed<" if n < g else "closed>=", 1., 1., (D/g if n < g else d/(d+g))
    if n >= g:
        t = tau(g, r, e, d)
        return "I", t, d*g/(e*r - d*g), d/(e + t*g)
    c = (r-a)/(g-n)
    rho = lambda t: r - t*g
    f = lambda t: t*e - d - t*rho(t)
    H = lambda t: f(t)*zs - (1-n/g)*rho(t)*xs
    Ps = lambda t: xs + ys + t*zs
    scale = c*e + d + c*abs(rho(c))
    fc = 0. if abs(f(c)) < 1e-11*scale else f(c)
    assert c > 0 and fc >= 0
    kap = lambda t: D/(g*Ps(t))
    if H(c) >= 0:
        lo, hi = 0., c
        for _ in range(200):
            m = (lo+hi)/2
            lo, hi = (m, hi) if H(m) < 0 else (lo, m)
        t = hi
        assert rho(t) > 0
        return "IIa", t, D/(rho(t)*Ps(t)), kap(t)
    assert rho(c) > 0
    if fc > 0:
        w = (1-n/g)*xs/Ps(c)*D/(fc*zs)
        assert w*rho(c)*Ps(c)/D > 1
        return "IIb", c, w, kap(c)
    return "IIc", c, (1 + 2*Ps(c)/(c*zs))*D/(rho(c)*Ps(c)), kap(c)


def cities(N=60000, factor=1.):
    """E >= 0 per city, E taken straight from its definition."""
    stat = {}
    for kind in ("closed", "assumption2", "K", "IIc"):
        for _ in range(N):
            q = draw(kind)
            g, d, n, mS, mI, mR = q
            a, r, e = mS + n, g + mI, d + mR
            x0, T = x0T(q)
            xs = x0*rng.uniform(.001, .999)
            ys = (x0-xs)/T
            zs = (n*xs + g*ys)/e
            case, t, w, kap = weights(q, xs, ys, zs)
            w, kap = w*factor, kap*factor
            sz = rng.choice([.01, .3, 2, 6])
            x, y, z = xs*np.exp(sz*rng.normal(size=20)), ys*np.exp(sz*rng.normal(size=20)), zs*np.exp(sz*rng.normal(size=20))
            if mS == 0:
                S = x+y+z
                x, y, z = x/S, y/S, z/S
            P, Ps = x+y+t*z, xs+ys+t*zs
            dP = mS - mS*x - mI*y - mR*z + (t-1)*(g*y + n*x - e*z)
            if mS == 0:
                dP = 0*x
            parts = [r*ys*np.log(x/xs), -(1-xs/x)*(mS + d*z - a*x), -w*(1-Ps/P)*dP, -kap*(1-zs/z)*(g*y+n*x-e*z)]
            E = sum(parts)
            size = sum(abs(v) for v in parts) + r*ys + d*zs + mS + a*xs + w*(mS+mI+mR)
            rel = (E/size).min()
            cnt, mn = stat.get((kind, case), (0, 1))
            stat[(kind, case)] = (cnt+20, min(mn, rel))
    for key, (cnt, mn) in sorted(stat.items()):
        print("E>=0 %-12s %-9s states %8d  min E/size %.1e" % (*key, cnt, mn))
        assert (mn > -1e-9) if factor == 1 else (mn < -1e-3)


def gfun(kind, c, y):
    return np.where(kind == 0, y, np.where(kind == 1, y/(1+c*y), np.where(kind == 2, -np.expm1(-c*y)/c, np.minimum(y, c))))


def network(kind_list, target):
    m = len(kind_list)
    Q = np.array([draw(k) for k in kind_list]).T
    W = np.exp(rng.normal(size=(m, m)))*(rng.random((m, m)) < .4)
    for i in range(m):
        W[i, (i+1) % m] += np.exp(rng.normal())
    kd, c = rng.integers(0, 4, (m, m)), np.exp(rng.normal(size=(m, m)))
    X = np.array([x0T(Q[:, i]) for i in range(m)])
    r = Q[0] + Q[4]
    R0 = max(abs(np.linalg.eigvals(X[:, :1]*W/r)))
    return Q, W*target/R0, kd, c, X[:, 0], X[:, 1]


def field(s, Q, W, kd, c):
    g, d, n, mS, mI, mR = Q
    x, y, z = s.reshape(3, -1)
    F = (W*gfun(kd, c, np.maximum(y, 0)[None, :])).sum(1)
    return np.concatenate([mS*(1-x) - n*x + d*z - x*F, x*F - (g+mI)*y, g*y + n*x - (d+mR)*z])


def networks(N=400):
    worst, far = -1, 0
    for trial in range(N):
        m = int(rng.integers(1, 5))
        kinds = list(rng.choice(["closed", "assumption2", "K", "IIc"], m))
        Q, W, kd, c, x0, T = network(kinds, rng.uniform(1.05, 5))
        r = Q[0]+Q[4]
        y = x0/T
        for _ in range(200000):
            F = (W*gfun(kd, c, y[None, :])).sum(1)
            yn = x0*F/(r+T*F)
            if max(abs(yn/y-1)) < 1e-15:
                break
            y = yn
        ys, xs = y, x0-T*y
        zs = (Q[2]*xs+Q[0]*ys)/(Q[1]+Q[5])
        L = xs[:, None]*W*gfun(kd, c, ys[None, :])
        M = L/L.sum(1)[:, None]
        mm = np.linalg.lstsq(np.vstack([M.T-np.eye(m), np.ones(m)]), np.r_[np.zeros(m), 1], rcond=None)[0]
        assert (mm > 0).all()
        cc = mm/L.sum(1)
        tw = np.array([weights(Q[:, i], xs[i], ys[i], zs[i])[1:] for i in range(m)]).T
        for _ in range(100):
            s = np.concatenate([xs, ys, zs])*np.exp(rng.choice([.1, 1, 4])*rng.normal(size=3*m))
            x, y, z = s.reshape(3, -1)
            cl = Q[3] == 0
            S = np.where(cl, x+y+z, 1)
            x, y, z = x/S, y/S, z/S
            dx, dy, dz = field(np.concatenate([x, y, z]), Q, W, kd, c).reshape(3, -1)
            P, Ps = x+y+tw[0]*z, xs+ys+tw[0]*zs
            dP = np.where(cl, 0, dx+dy+tw[0]*dz)
            pr = np.array([(1-xs/x)*dx, (1-ys/y)*dy, tw[1]*(1-Ps/P)*dP, tw[2]*(1-zs/z)*dz])*cc
            worst = max(worst, pr.sum()/abs(pr).sum())
    print("V' on mixed networks, pairwise saturation: max V'/size %.1e" % worst)
    assert worst < 1e-7


def trajectories(N=60):
    """Starts without infection at R0 > 1 under (K) alone, and small infected starts."""
    bad, ymax = [0, 0, 0], [0, 0, 0]
    for trial in range(N):
        m = int(rng.integers(1, 4))
        for j, R in enumerate((3., 3., .8)):
            kinds = list(rng.choice(["closed", "K" if j < 2 else "assumption2"], m))
            Q, W, kd, c, x0, T = network(kinds, R)
            z0 = Q[2]*x0/(Q[1]+Q[5])
            y0 = np.zeros(m)
            if j:
                y0[0] = 1e-3*x0[0]
            if j == 0:
                x = np.where(Q[3] == 0, 1, 3*rng.random(m)); z = np.where(Q[3] == 0, 0, 3*rng.random(m))
            else:
                x, z = x0-y0, z0
            # y = 0 is invariant but unstable at R0 > 1: hold it exactly, or solver noise in y grows
            keep = np.concatenate([np.ones(m), np.full(m, float(j > 0)), np.ones(m)])
            sol = solve_ivp(lambda _, u, *p: keep*field(u*keep, *p), (0, 20000), np.concatenate([x, y0, z]), args=(Q, W, kd, c), method="LSODA", rtol=1e-9, atol=1e-13)
            end = sol.y[:, -1]
            if j != 1:
                ok = np.abs(end-np.concatenate([x0, 0*x0, z0])).max() < 1e-5
            else:
                ok = end[m:2*m].min() > 0 and np.abs(field(end, Q, W, kd, c)).max() < 1e-7
            bad[j] += not ok
            ymax[j] = max(ymax[j], sol.y[m:2*m].max())
    print("trajectories not at the predicted limit: no infection %d, infected R0=3 %d, infected R0=0.8 %d, of %d each" % (*bad, N))
    print("largest y in the runs without infection: %g" % ymax[0])


def disease_free(N=200000):
    """Section 4 constants under (K) alone: s > 0 and lam > 0 in open cities."""
    lo = 1.
    for _ in range(N):
        g, d, n, mS, mI, mR = draw("K")
        a, e = mS + n, d + mR
        if n == 0:
            assert e > a
            s = d/(e-a)
        else:
            q = e - a
            s = 2*d/(q + np.sqrt(q*q + 4*n*d)) if q > 0 else (-q + np.sqrt(q*q + 4*n*d))/(2*n)
        lo = min(lo, (a - s*n)/a)
        assert s > 0
    print("(K) alone, no infection: min lam/a = %.1e" % lo)
    assert lo > 0


PARTS = {"symbolic": symbolic, "cities": cities, "networks": networks, "trajectories": trajectories,
         "disease_free": disease_free}


def control():
    """Positive control: the same test must fail with weights w, kappa scaled by 0.3."""
    print("control, weights times 0.3")
    cities(20000, .3)


PARTS["control"] = control
for name in sys.argv[1:] or PARTS:
    PARTS[name]()
