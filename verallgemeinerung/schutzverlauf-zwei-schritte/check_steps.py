"""Random test of every inequality used in SATZ.md, sections 3 to 5 (floating point: a hint, not a proof).
Each line: number of points that satisfy the hypotheses, number of violations, smallest slack (should be >= -1e-9 relative)."""
import sys, numpy as np
np.seterr(all='ignore'); rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0); N = 3_000_000
lu = lambda lo, hi: 10**rng.uniform(lo, hi, N)
mix = lambda *v: np.choose(rng.integers(len(v), size=N), v)
ln = np.log
def report(name, hyp, slack, scale=1.0):
    hyp = hyp & np.isfinite(slack); s = (slack/(1+np.abs(scale)))[hyp]
    print(f"{name:58s} points {hyp.sum():8d}  violated {(s < -1e-9).sum():6d}  min {s.min() if len(s) else float('nan'):.1e}")
M = lambda x: np.where(np.abs(x-1) < 1e-7, 1+(x-1)/2, x*ln(x)/(x-1))

# ---------- Lemma B and B', B'' ----------
X1 = 1-mix(rng.random(N), lu(-5, 0)); X2 = 1+mix(lu(-5, 0), lu(-1, 4)); L = ln(X2)
E0 = (1-X1)/(X2-1); om = mix(np.zeros(N), rng.random(N), 1-lu(-4, 0))
bhat = lambda b, om: b*(b/X2+L-om)/(b-om)
W = 1+(1-om)*E0
G = lambda beta, b: W*(beta/b-1)+b/X1-beta+ln(X1)
b = mix(rng.random(N), 1-lu(-5, 0), M(X2)*(1+lu(-5, 4)))
sc = W*np.abs(bhat(b, om)/b-1)+b/X1+np.abs(ln(X1))
report("Lemma B, b<=1", (b <= 1) & (om < b), G(bhat(b, om), b), sc)
report("Lemma B, b>=M(X2)", (b >= M(X2)) & (om < b), G(bhat(b, om), b), sc)
bg = mix(1+lu(-4, 1)); report("  control: 1<b<M(X2) must fail", (bg < M(X2)) & (bg > 1) & (om < bg), G(bhat(bg, om), bg))
r = X2/X1; report("  R decreasing: 2rM'(r)<=1+M(r)", r > 1.001, 1+M(r)-2*r*(r-1-ln(r))/(r-1)**2, M(r))
b2 = b; b1 = b2*mix(rng.random(N), 1-lu(-5, 0)); be = bhat(b2, om); sc = W*np.abs(be/b1-1)+b1/X1+be
report("Lemma B' (b1<=b2<=1)", (b2 <= 1) & (om < b2), G(be, b1), sc)
report("Lemma B'' (1<b1<=b2, b2>=M, W>=b1)", (b2 >= M(X2)) & (b1 > 1) & (om < b2) & (W >= b1), G(be, b1), sc)

y, X = rng.random(N), 1+mix(lu(-4, 0), lu(0, 4)); t = rng.random(N)/X
report("A1 inequality: 1/y<=X<=1/t", (X >= 1/y), -(1-y+t*(y*X-1)-ln(X)), ln(X))

# ---------- pairs of points on one curve ----------
def pair(centre):
    """earlier point 2 -> later point 1 (a, b decrease), k = 1/sigma"""
    th = mix(rng.random(N), lu(-5, 0), 1-lu(-4, 0)); k = lu(-2, -.05) if 'control' in centre else 1+mix(lu(-3, 0), lu(0, 3))
    b2 = np.exp(mix(-lu(-4, .7), lu(-4, .7))); a2 = np.exp(mix(-lu(-4, 1), lu(-4, 1)))
    d = mix(lu(-4, 1.5), lu(-4, 1.5)/k*3); b1 = b2*np.exp(-d); a1 = a2*np.exp(-k*d)
    if centre == 'edge':   # choose m so that omega = w(earlier point) is prescribed
        q = (a2-1)+k*(1-th)/th*(b2-1); omv = mix(np.zeros(N), rng.random(N), lu(-4, 0)); m = (1-omv)/q
    else: m = lu(-4, 4)*mix(np.ones(N), 1/k)
    return th, k, m, a1, b1, a2, b2
for centre in ('edge', 'free', 'control k<1, i.e. sigma>1'):
    print('--- pairs,', centre)
    th, k, m, a1, b1, a2, b2 = pair(centre); et = 1-th; n = m*et*k/th
    w = lambda a, b: 1-m*(a-1)-n*(b-1)
    w1, w2 = w(a1, b1), w(a2, b2); X1, X2 = th*a1+et*b1, th*a2+et*b2; t1, t2 = b1/a1, b2/a2; L = ln(X2)
    ok = (m > 0) & (w2 >= 0) & (X1 > 1e-200)
    phi = lambda beta, a, b, w, X: w*(1-beta/b)-(b/a)*(1-beta*X/b)-ln(X)
    scl = lambda a, b, w, X: np.abs(w)+b/a+np.abs(ln(X))
    co1, co2 = t1*X1-w1, t2*X2-w2
    for a, b, ww, X, co, t in ((a1, b1, w1, X1, co1, t1), (a2, b2, w2, X2, co2, t2)):
        s = scl(a, b, ww, X)
        report("(W1) X>=1, w>1 => a>1>b", ok & (X >= 1) & (ww > 1+1e-9), np.minimum(a-1, 1-b))
        report("(W2) X<=1, w<1 => a<1<b", ok & (X <= 1) & (ww < 1-1e-9), np.minimum(1-a, b-1))
        report("(V1)", ok & ((b-1)*(ww-1) <= 0), -phi(1., a, b, ww, X), s+ww/b+X/a)
        report("(V2)", ok & (((X >= 1) & (t*X <= 1)) | ((X <= 1) & (t*X >= 1))), -phi(b, a, b, ww, X), s)
        report("(V3)", ok & ((X-1)*(ww-1) <= 0), -phi(b/X, a, b, ww, X), s)
    # main claim: no l > u.  value at which phi vanishes at each point
    z1, z2 = -phi(0., a1, b1, w1, X1)*b1/co1, -phi(0., a2, b2, w2, X2)*b2/co2
    s12 = np.abs(z1)+np.abs(z2)
    report("l(later) <= u(earlier)", ok & (co1 < 0) & (co2 > 0), z2-z1, s12)
    report("l(earlier) <= u(later)", ok & (co1 > 0) & (co2 < 0), z1-z2, s12)
    if 'control' in centre: break
    # case A1: lower point earlier (index 2), upper point later (index 1)
    A1 = ok & (co2 < 0) & (co1 > 0) & (b1 < 1) & (w1 < 1)
    report("A1: phi at earlier point, beta=b(later)", A1, -phi(b1, a2, b2, w2, X2), scl(a2, b2, w2, X2))
    # case A2 / B2: upper point earlier (index 2), lower point later (index 1)
    om = w2; u = z2; bs = b2*(b2/X2+L-om)/(b2-om); Wl = 1+(1-om)*(1-X1)/(X2-1)
    D = (u-bs)
    A2 = ok & (co2 > 0) & (co1 < 0) & (b2 < 1) & (w2 < 1) & (X1 < 1) & (X2 > 1)
    report("A2: W <= w1", A2, w1-Wl, w1); report("A2: u>=beta*>=b2", A2, np.minimum(u-bs, bs-b2), u)
    A2b = A2 & (a1 > b1) & (u < np.minimum(1, b1/X1))
    report("A2, a1>b1: gain >= loss", A2b, (Wl-b1)*D/b1-et*(a1-b1)*(b1-u*X1)/(a1*X1), (Wl-b1)*D/b1)
    report("A2: phi1(u)<=0", A2 & (u < 1), -phi(u, a1, b1, w1, X1), scl(a1, b1, w1, X1)+w1*u/b1)
    B2 = ok & (co2 > 0) & (co1 < 0) & (b1 > 1) & (w1 > 1) & (X2 > 1) & (t2*(X2-1) > L)
    report("B2: W >= w1", B2, Wl-w1, w1); report("B2: b2>=M(X2)", B2, b2-M(X2), b2); report("B2: u>=1", B2, u-1, u)
    B2b = B2 & (t2 > 1) & (u < b1)
    report("B2, t2>1: gain >= loss", B2b, (t1-b1/X1)*(b1-u*X1)-(Wl-b1)*(-D), (Wl-b1)*D)
