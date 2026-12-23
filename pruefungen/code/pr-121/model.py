"""Random networks that MIX cities of type Z (new condition, not (K)), K, B (neither (K) nor (Z)) and C (closed).
Written from the model equations and from the definitions in the three SATZ files; no code of the author is used."""
import numpy as np
CURVES = 4                                       # per pair: y, y/(1+cy), (1-exp(-cy))/c, min(y, c)
def curve(t, c, y):
    return np.where(t == 0, y, np.where(t == 1, y/(1 + c*y), np.where(t == 2, -np.expm1(-c*y)/c, np.minimum(y, c))))

def rates(rng, kind, sd, kmax=2., kmin=1.):
    """returns muS, muI, muR, gamma, delta, nu, k"""
    while True:
        mI, mR, ga, de = np.exp(rng.normal(size=4)*sd); nu = 0. if rng.random() < .35 else ga*np.exp(rng.normal()*1.5)
        if kind == 'C': return 0., 0., 0., ga, de, nu, 0.
        r, e = ga + mI, de + mR; tau = ((r - e) + np.hypot(r - e, 2*np.sqrt(ga*de)))/(2*ga); q1 = (ga*mR + de*mI + mI*mR)/(e + ga*tau)
        k = {'Z': kmin + (kmax - kmin)*rng.random()**rng.choice([.3, 1, 3]), 'K': 1 - rng.random()**2*1.5, 'B': 2 + np.exp(rng.normal()*1.5)}[kind]
        if kind == 'Z' and rng.random() < .15: k = kmax
        if kind == 'K' and rng.random() < .15: k = 1.
        mS = k*q1 + tau*nu - nu
        if mS > 1e-3*q1: return mS, mI, mR, ga, de, nu, k

class City: pass
def city(rng, kind, sd, **kw):
    for _ in range(1000):
        c = City(); c.kind = kind; c.mS, c.mI, c.mR, c.ga, c.de, c.nu, c.k = rates(rng, kind, sd, **kw)
        c.a, c.r, c.e = c.mS + c.nu, c.ga + c.mI, c.de + c.mR; ga, de, nu, a, r, e = c.ga, c.de, c.nu, c.a, c.r, c.e
        if kind == 'C': c.x0 = de/(de + nu); Tc = (ga + de)/(de + nu)
        else: c.x0 = c.mS*e/(a*e - de*nu); Tc = (r*e - ga*de)/(a*e - de*nu)
        u = 1/(1 + np.exp(-rng.normal()*2)); u = 1 - 10**rng.uniform(-3, 0) if kind == 'B' and rng.random() < .7 else u
        c.X = c.x0*u; c.Y = (c.x0 - c.X)/Tc; c.Z = (ga*c.Y + nu*c.X)/e; c.J = r*c.Y; c.F = c.J/c.X
        if not c.Y > 0: continue
        if kind != 'C':
            c.L, c.M = r*e - ga*de, a*e - de*nu; c.B = e*c.M + a*r*r + ga*de*(r + a + e)
            c.eps = min(a, r*c.M/c.L, c.B/(r*r + e*e + 2*ga*de)); P = c.mS/(a*c.X); c.Pb = P
            c.isB = (c.F < c.eps*(1 + P) and c.F < 2*(c.eps - a + a*P)) if P >= 1 else c.F < 2*c.eps*P
            c.tau = ((r - e) + np.hypot(r - e, 2*np.sqrt(ga*de)))/(2*ga); c.q2 = e + ga*c.tau; c.q1 = c.L/c.q2
            if kind == 'B' and not c.isB: continue
        return c
    return city(rng, 'Z', sd, **{k_: v for k_, v in kw.items()})

def network(rng, kinds=None, nmax=5, sd=None, **kw):
    n = rng.integers(1, nmax + 1); sd = sd or rng.choice([.7, 1.5])
    kinds = kinds or ['Z'] + list(rng.choice(['Z', 'K', 'B', 'C'], n - 1))
    C = [city(rng, t, sd, **kw) for t in kinds]; n = len(C); Y = np.array([c.Y for c in C]); J = np.array([c.J for c in C]); X = np.array([c.X for c in C])
    A = rng.random((n, n))**4*(rng.random((n, n)) < .6); A[np.arange(n), (np.arange(n) + 1) % n] += .05 + rng.random(n)      # a cycle: irreducible
    A /= A.sum(1, keepdims=True); typ = rng.integers(0, CURVES, (n, n)); sat = np.exp(rng.normal(size=(n, n)))/Y
    sat = np.where(typ == 3, Y*np.where(rng.random((n, n)) < .5, 1., np.exp(rng.normal(size=(n, n)))), sat)                   # min(y,c): kink exactly at y* in half of them
    W = A*(J/X)[:, None]/curve(typ, sat, Y[None, :])
    w, v = np.linalg.eig(A.T); m = np.abs(v[:, np.argmax(w.real)].real)
    return C, W, typ, sat, m/J                                                                                               # c_i = m_i/J_i*

def force(net, y):
    _, W, typ, sat, _ = net; return (W*curve(typ, sat, y[..., None, :])).sum(-1)
def par(C, f): return np.array([getattr(c, f) for c in C])
def rhs(net, x, y, z):
    C = net[0]; F = force(net, y); mS, a, r, e, ga, de, nu = (par(C, f) for f in ('mS', 'a', 'r', 'e', 'ga', 'de', 'nu'))
    J = x*F; return mS - a*x + de*z - J, J - r*y, ga*y + nu*x - e*z, J
