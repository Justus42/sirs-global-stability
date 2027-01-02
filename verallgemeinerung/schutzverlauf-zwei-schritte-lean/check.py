"""Random test of BEWEIS.md (floating point: a hint, not a proof). Every block prints the number of admissible
samples, the number of violations and the smallest slack; lines marked CONTROL must show violations."""
import numpy as np
np.seterr(all='ignore'); rng = np.random.default_rng(0); N = 2_000_000; ln = np.log
lu = lambda lo, hi: 10**rng.uniform(lo, hi, N)
mix = lambda *v: np.choose(rng.integers(len(v), size=N), v)
def report(name, hyp, slack, scale=1.0):
    hyp = hyp & np.isfinite(slack); s = (slack/(1+np.abs(scale)))[hyp]
    print(f"{name:52s} samples {hyp.sum():8d}  violated {(s < -1e-9).sum():6d}  min {s.min() if len(s) else float('nan'):.1e}")

# --- Lemmas 2 to 4
X1 = 1-mix(rng.random(N), lu(-5, 0)); X2 = 1+mix(lu(-5, 0), lu(-1, 4)); L = ln(X2); M = X2*L/(X2-1)
om = mix(np.zeros(N), rng.random(N), 1-lu(-4, 0)); W = 1+(1-om)*(1-X1)/(X2-1)
star = lambda b: b*(b/X2+L-om)/(b-om)
G = lambda be, b: W*(be/b-1)+b/X1-be+ln(X1)
sc = lambda be, b: W*np.abs(be/b-1)+b/X1+np.abs(be)+np.abs(ln(X1))
b2 = mix(rng.random(N), 1-lu(-5, 0)); b1 = b2*mix(rng.random(N), 1-lu(-5, 0)); be = star(b2); ok = (om < b2) & (b1 > 0)
report("Lemma 2", ok, G(be, b2), sc(be, b2)); report("Lemma 3", ok, G(be, b1), sc(be, b1))
b2 = np.maximum(M, 1)*(1+lu(-5, 3)); b1 = 1+(b2-1)*mix(rng.random(N), 1-lu(-5, 0), lu(-4, 0)); be = star(b2)
report("Lemma 4", (b1 > 1) & (W >= b1) & (b2 >= M), G(be, b1), sc(be, b1))
b2 = 1+(M-1)*rng.random(N); be = star(b2)
report("CONTROL Lemma 4 for 1 < b1 = b2 < M, any W", (b2 > 1) & (om < b2), G(be, b2), sc(be, b2))

# --- Theorem A as l < u: whole curves, and what happens near q = 0
def curve(et, k, mu, q, n=3000):
    e = (k-1)*et; w = lambda a, b: 1-mu*((1-et)*(a-1)+et*(b-1)+e*(b-1))
    lo, hi = -80., 40.
    for _ in range(100):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if w(np.exp(q+k*mid), np.exp(mid)) > 0 else (lo, mid)
    s = lo-np.concatenate([[0], np.geomspace(1e-7, 40, n)]); b = np.exp(s); a = np.exp(q+k*s)
    X = (1-et)*a+et*b; t = b/a; ww = np.maximum(w(a, b), 0); ok = (a > 1e-250)
    z = b*(ww-t-ln(X))/(ww-t*X); up, dn = ok & (t*X > ww), ok & (t*X < ww)
    return (z[dn].max() if dn.any() else -np.inf), (z[up].min() if up.any() else np.inf)
def sample(ctl=False):
    et = rng.choice([rng.random(), 10**rng.uniform(-3, 0), 1-10**rng.uniform(-3, 0)])
    k = 10**rng.uniform(-1, -.1) if ctl else 1+10**rng.uniform(-2, 1.7)
    return et, k, 10**rng.uniform(-3, 3)
for ctl in (False, True):
    gap = []; n = 6000 if not ctl else 1500
    for _ in range(n):
        et, k, mu = sample(ctl); q = rng.choice([-1, 1])*10**rng.uniform(-1.5, 1)
        l, u = curve(et, k, mu, q); lo, hi = max(l, 0), min(u, 1/et)
        gap.append((hi-lo)/(1+abs(lo)))
    gap = np.array(gap); print(f"{'CONTROL sigma > 1' if ctl else 'Theorem A, [0,1/eta] meets (l,u)'}: curves {n}, violated {(gap <= 0).sum()}, min gap {gap.min():.1e}")
worst = {}
for q in (1e-1, 1e-2, 1e-3, 1e-4):
    r2 = np.random.default_rng(5); d = []
    for _ in range(60):
        et, k, mu = r2.uniform(.1, .9), 1+10**r2.uniform(-1, 1), 10**r2.uniform(-1, 1)
        for s in (-1, 1):
            l, u = curve(et, k, mu, s*q); d.append(max(l-1, 1-u, 0))
    worst[q] = max(d)
print("distance from 1 to the admissible set, worst of 120 curves:", {q: f"{v:.1e}" for q, v in worst.items()})

# --- identity (9) along a course with a jumping force of infection, one fixed curve-wise beta = midpoint of (l,u)
def state(c, de, sg, F):
    rho = 1/((de+F)/(de+sg*F)+F/c); x = rho/(1+sg*F/de); return rho, x, x*F/de, rho*F/c
bad = 0; err = 0; low = np.inf
for _ in range(20):
    c, de, sg, Fs = 10**rng.uniform(-1, 1), 10**rng.uniform(-1, 1), rng.uniform(.1, .9), 10**rng.uniform(-1, 1)
    rho, xs, ps, zs = state(c, de, sg, Fs); et = sg*ps/rho; k = 1/sg; mu = xs/(zs*(1-et)); Js = rho*Fs
    x, p = rng.dirichlet([1, 1, 1])[:2]
    for _ in range(25):
        F = Fs*10**rng.uniform(-1, 1); z = 1-x-p; S = x+sg*p; a, b, w, X, t = x/xs, p/ps, z/zs, S/rho, p/ps*xs/x
        l, u = curve(et, k, mu, ln(a)-k*ln(b)); be = (max(l, 0)+min(u, 1/et))/2
        dx, dp = -F*x+de*p, -sg*F*p+c*z-de*p
        dU = dx+dp-rho*dx/x+sg*ps*be*(dx/x-k*dp/p)
        phi = w*(1-be/b)-t*(1-be*X/b)-ln(X); rhs = Js*ln(S/rho)-S*F+rho*F+Js*phi
        err = max(err, abs(dU-rhs)/(1+abs(dU)+abs(Js*w/b))); bad += phi > 1e-9*(1+w/b+t); low = min(low, -phi)
        h = .2/(c+de+F)
        for _ in range(20): x, p = x+h/4*(-F*x+de*p), p+h/4*(-sg*F*p+c*(1-x-p)-de*p)
print(f"identity (9): 500 states, largest relative error {err:.1e}; D < 0 in {bad} states, smallest D/J* {low:.1e}")
