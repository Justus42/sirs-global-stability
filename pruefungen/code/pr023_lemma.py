"""PR 23, independent check of the lemma H >= 0.

Part 1 (exact, sympy): the model identities and two decompositions of Q into visibly nonnegative terms.
Together with ln t <= t - 1 they are a complete proof for all 0<G<1, s>0, 0<x<=1.
Part 2 (interval arithmetic, outward rounding): Q >= 0 on a compact box, WITHOUT using the decompositions.
  Outside a tube around the zero set {x=G, s=1}: branch and bound shows Q > 0.
  Inside the tube: Q and its (x,s)-gradient vanish on the zero set and the (x,s)-Hessian is positive definite.
Controls: the same branch and bound must fail on two altered functions that do become negative.
"""
import sys, time
import numpy as np
import sympy as sp

def part1():
    x, G, s = sp.symbols('x G s', positive=True)
    y, z, g, d = sp.symbols('y z gamma delta', positive=True)
    w = sp.symbols('w', real=True)
    k = g + d
    W = 1 - k/g*z
    X = 1 - y - z
    checks = {}
    checks["w' = kappa (x-w)"] = -k/g*(g*y - d*z) - k*(X - W)
    H = (1-w)*(G/x-1) + (1-G)*sp.log(x/G) - (1-G)*(w-G)*(x-w)/(1-w)
    Phi = -w - (1-G)*sp.log(1-w)
    checks["Phi' = (w-G)/(1-w)"] = sp.diff(Phi, w) - (w-G)/(1-w)
    Q = s*(G/x-1) + sp.log(x/G) - (1-s)/s*(x-G) + (1-G)*(1-s)**2/s
    checks["H = (1-G) Q"] = H.subs(w, 1-s*(1-G)) - (1-G)*Q
    # Case A: Q = [ln(x/G)-1+G/x] + (1-x)(1-s)(x-Gs)/(sx)
    checks["case A"] = Q - (sp.log(x/G) - 1 + G/x) - (1-x)*(1-s)*(x-G*s)/(s*x)
    # Case B: Q = [t-1-ln t]_{t=sG/x} + [ln s-1+1/s] + (1-s)(Gs-x)/s
    t = s*G/x
    checks["case B"] = Q - (t-1-sp.log(t)) - (sp.log(s)-1+1/s) - (1-s)*(G*s-x)/s
    checks["Q_x"] = sp.diff(Q, x) - (-s*G/x**2 + 1/x - (1-s)/s)
    checks["Q_s"] = sp.diff(Q, s) - (G/x - 1 + (x-G)/s**2 + (1-G)*(1-1/s**2))
    checks["Q_xx"] = sp.diff(Q, x, 2) - (2*s*G/x**3 - 1/x**2)
    checks["Q_xs"] = sp.diff(Q, x, s) - (1/s**2 - G/x**2)
    checks["Q_ss"] = sp.diff(Q, s, 2) - 2*(1-x)/s**3
    on = {x: G, s: 1}
    checks["Q=0 on zero set"] = Q.subs(on)
    checks["Q_x=0 on zero set"] = sp.diff(Q, x).subs(on)
    checks["Q_s=0 on zero set"] = sp.diff(Q, s).subs(on)
    ok = True
    for name, e in checks.items():
        r = sp.simplify(sp.expand_log(sp.expand(sp.simplify(e)), force=True))
        print(f"  {'ok ' if r == 0 else 'BAD'} {name}" + ("" if r == 0 else f"  -> {r}"))
        ok &= r == 0
    return ok

# --- outward rounded interval arithmetic on arrays (lo, hi)
dn = lambda a: np.nextafter(a, -np.inf)
up = lambda a: np.nextafter(a, np.inf)
def add(a, b): return dn(a[0]+b[0]), up(a[1]+b[1])
def sub(a, b): return dn(a[0]-b[1]), up(a[1]-b[0])
def mul(a, b):
    p = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
    return dn(np.minimum.reduce(p)), up(np.maximum.reduce(p))
def inv(a):                                   # a > 0
    return dn(1/a[1]), up(1/a[0])
def sq(a):
    m = np.where((a[0] <= 0) & (a[1] >= 0), 0., np.minimum(a[0]**2, a[1]**2))
    return np.maximum(dn(m), 0.), up(np.maximum(a[0]**2, a[1]**2))
def log(a):                                   # numpy log error < 4 ulp; widen by 8
    l, h = np.log(a[0]), np.log(a[1])
    return l - 8*np.spacing(np.abs(l)), h + 8*np.spacing(np.abs(h))
one = (1., 1.)
def cst(c, a): return mul((np.full_like(a[0], c),)*2, a)

def Q_iv(x, s, G, third=1.0, xcoef=1.0):
    """Natural extension of Q. third / xcoef alter Q for the controls."""
    si = inv(s)
    a = mul(s, sub(mul(G, inv(x)), one))
    b = sub(log(x), log(G))
    r = sub(si, one)                           # (1-s)/s
    c = mul(r, sub(x, G))
    d = mul(sub(one, G), mul(sq(sub(one, s)), si))
    return add(sub(add(a, cst(xcoef, b)), cst(third, c)), cst(third, d))

def grads(x, s, G):
    xi, si = inv(x), inv(s)
    Gx = mul(G, xi)
    Qx = sub(sub(xi, mul(mul(s, Gx), xi)), sub(si, one))
    Qs = add(add(sub(Gx, one), mul(sub(x, G), sq(si))), mul(sub(one, G), sub(one, sq(si))))
    r = sub(si, one)
    QG = sub(add(sub(mul(s, xi), inv(G)), r), mul(sq(sub(one, s)), si))
    return Qx, Qs, QG

def lower(b, **kw):
    x, s, G = (b[:, 0], b[:, 1]), (b[:, 2], b[:, 3]), (b[:, 4], b[:, 5])
    L = Q_iv(x, s, G, **kw)[0]
    if not kw:                                 # mean value form as second lower bound
        c = [0.5*(v[0]+v[1]) for v in (x, s, G)]
        Qc = Q_iv(*[(m, m) for m in c])
        acc = Qc
        for g, v, m in zip(grads(x, s, G), (x, s, G), c):
            acc = add(acc, mul(g, (dn(v[0]-m), up(v[1]-m))))
        L = np.maximum(L, acc[0])
    return L

def bnb(box, tx, ts, maxdepth, limit, **kw):
    """Return (number of boxes treated, unresolved boxes). Boxes inside the tube |x-G|<=tx,|s-1|<=ts are skipped."""
    b = np.array([box], float); n = 0
    for depth in range(maxdepth):
        n += len(b)
        in_tube = (up(b[:, 1]-b[:, 4]) <= tx) & (dn(b[:, 0]-b[:, 5]) >= -tx) & (b[:, 2] >= 1-ts) & (b[:, 3] <= 1+ts)
        b = b[~in_tube]
        L = np.concatenate([lower(c, **kw) for c in np.array_split(b, max(1, len(b)//400000))]) if len(b) else np.array([])
        b = b[~(L > 0)]
        if len(b) == 0 or len(b) > limit: break
        # split the side that is relatively widest
        wd = np.stack([(b[:, 1]-b[:, 0])/b[:, 1], (b[:, 3]-b[:, 2])/b[:, 3], (b[:, 5]-b[:, 4])/b[:, 5]], 1)
        j = wd.argmax(1); i = np.arange(len(b))
        m = 0.5*(b[i, 2*j]+b[i, 2*j+1])
        l, r = b.copy(), b.copy()
        l[i, 2*j+1] = m; r[i, 2*j] = m
        b = np.concatenate([l, r])
    return n, b

def tube(G0, G1, tx, ts, N):
    """Hessian positive definite on the tube."""
    Ge = np.linspace(G0, G1, N+1)
    G = (Ge[:-1], Ge[1:])
    x = (dn(G[0]-tx), np.minimum(up(G[1]+tx), 1.0))
    s = (np.full(N, 1-ts), np.full(N, 1+ts))
    xi, si = inv(x), inv(s)
    Qxx = sub(cst(2., mul(mul(s, G), mul(xi, sq(xi)))), sq(xi))
    Qxs = sub(sq(si), mul(G, sq(xi)))
    Qss = cst(2., mul(sub(one, x), mul(si, sq(si))))
    det = sub(mul(Qxx, Qss), sq(Qxs))
    return Qxx[0].min(), det[0].min()

if __name__ == '__main__':
    print("Part 1, exact identities"); ok = part1()
    print("Part 2, interval arithmetic")
    t0 = time.time()
    G0, G1 = 0.05, 0.95
    tx, ts = 0.001, 0.001
    h = tube(G0, G1, tx, ts, 20000)
    print(f"  tube |x-G|<={tx}, |s-1|<={ts}: min Q_xx >= {h[0]:.3g}, min det >= {h[1]:.3g}")
    ok &= h[0] > 0 and h[1] > 0
    box = [0.02, 1.0, 0.02, 50.0, G0, G1]
    n, rest = bnb(box, tx, ts, 90, 30_000_000)
    print(f"  box x,s,G = {box}: {n} boxes, unresolved {len(rest)}, {time.time()-t0:.0f} s")
    ok &= len(rest) == 0
    for name, kw in (("factor 1.2 on the third term", dict(third=1.2)), ("factor 0.9 on ln(x/G)", dict(xcoef=0.9))):
        n, rest = bnb(box, tx, ts, 45, 300_000, **kw)
        c = rest[:, ::2] if len(rest) else np.zeros((0, 3))
        neg = 0
        if len(c):
            hi = Q_iv(*[(c[:, i], c[:, i]) for i in range(3)], **kw)[1]
            neg = int((hi < 0).sum())
        print(f"  control, {name}: unresolved {len(rest)}, certified negative points {neg}")
        ok &= neg > 0
    # x > 1 is not a state; the lemma must be allowed to fail there
    print("RESULT", "all ok" if ok else "PROBLEM"); sys.exit(not ok)
