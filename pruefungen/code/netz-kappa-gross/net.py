"""Own network check.  V is coded as a function of the state; V' is Im V(X + i h F)/h with F the model in ORIGINAL rates (births separate).
City kinds: 'new' (kappa>gamma, section 4 of the text at ab65384), 'A' (kappa<=gamma, [A] sect. 6), 'd0' (delta=0), 'B' ([I] part B, type II)."""
import numpy as np, sys
from collections import Counter
tally = Counter()
rng = np.random.default_rng(int(sys.argv[1])); variant = sys.argv[2] if len(sys.argv) > 2 else ''
def city(kind, L):
    while True:
        al, ga, de, ka, nu, mu = np.exp(rng.uniform(-L, L, 6)); z = rng.random(3)
        if z[0] < .3: mu = 0.
        if z[1] < .15: nu = 0.
        if z[2] < .1: ka = 0.
        p = rng.choice([0, rng.random()])
        if kind == 'new' and rng.random() < .7: ka = ga * (1 + np.exp(rng.uniform(-2 * L, L)))
        if kind == 'd0': de = 0.; mu = mu or np.exp(rng.uniform(-L, L))
        k, g, n = ka + mu, ga + mu, nu + mu; r, m = al + k, al + g; G = r * g / m
        if kind == 'new' and ka > ga:                       # nu anywhere below kappa, with edges
            j = rng.random()
            if j < .3: nu = ka * rng.random()
            elif j < .5: nu = ka * (1 - np.exp(-rng.uniform(0, 3 * L)))
            elif j < .6 and mu < G < k: nu = G - mu
            n = nu + mu
            if rng.random() < .1 and nu < ga: de = (ga - nu) * (al + ka - nu) / (ka - nu) * (1 + 10 ** rng.uniform(-6, -1))   # near equality in (0)
        if kind == 'Na': nu = ka * (1 + np.exp(rng.uniform(-L, L))) * (rng.random() < .7) + (nu or 1.) * 1.; ka = max(ka, ga * 1.01); nu = max(nu, ka); n = nu + mu; k = ka + mu; r = al + k; G = r * g / m
        partB = ka > ga > nu and de * (ka - nu) < (ga - nu) * (al + ka - nu)
        good = dict(new=ka > ga and nu < ka and de * (ka - nu) > (ga - nu) * (al + ka - nu), Na=ka > ga and nu >= ka, A=ka <= ga, d0=True, B=partB)[kind]
        if good: return dict(kind=kind, al=al, ka=ka, ga=ga, de=de, nu=nu, mu=mu, p=p, k=k, g=g, n=n, r=r, m=m, G=G, A=n + de, X=(mu * (1 - p) + de) / (n + de))
H = lambda q: q - 1 - np.log(q)
def Lfun(c, rho, eps):
    th = c['g'] / c['r']; f = lambda R: np.log(1 - th + th * R) / (1 - th) - th / (1 - th) * np.log(R)
    if abs(th - 1) < 1e-6: f = lambda R: np.log(R) + 1 / R - 1
    rt = 1 - (1 - eps) / th
    if rt <= 0 or rho.real >= rt: return f(rho) / c['r']
    return (f(rt) - (1 - eps) / eps * np.log(rho / rt)) / c['r']
def prep(c, xs):
    G = c['G']; I = c['A'] * (1 - xs) / (G + c['de']); c.update(xs=xs, as_=I * c['g'] / c['m'], ys=I * c['al'] / c['m'], Js=G * I, I=I)
    de, nu, ka, ga, r, m = [c[q] / G for q in ('de', 'n', 'k', 'g', 'r', 'm')]; P = 1 / xs - 1
    if c['kind'] in ('d0', 'Na'): return
    HH = (nu + de) / (1 + de); l = 1 / (HH * P); b = 1 + nu * l; c.update(l=l, b=b, d_=de, nu_=nu, zs=b / de, P=P, HH=HH)
    if c['kind'] == 'new':
        D = ka - nu; c0 = (ka - 1) / (D * l)
        E = lambda e: nu + de - (1 - nu) * e * de
        Gf = lambda e: l * de * D * (m - e * de * D) / (m * b * E(e)); bf = lambda e: b * ((ka + de) / (de * D * l) + c0 * e)
        lo, hi = 0., m / (de * D)
        th = nu * l / b; gg = lambda e: Gf(e) * (bf(e) if bf(e) >= 1 else (1 + th * bf(e)) / (1 + th)); assert gg(0.) > 1
        for _ in range(200):
            mid = (lo + hi) / 2
            if gg(mid) > 1: lo = mid
            else: hi = mid
        c.update(th=th, eta=lo, be=bf(lo), c0=c0, k1=b * b / (de * D * l), k2=de * D / (m * E(lo)))
        assert E(lo) > 0
    if c['kind'] == 'B':
        n = c['n']; al, r1, r2 = c['al'], c['ga'] - c['nu'], c['al'] + c['ka'] - c['nu']; q = c['al'] + c['ka'] - c['ga']
        mm = np.array([al, c['ka'] - c['ga']]) / q; rr = np.array([r1, r2]); D = c['de']
        # f(P)=1-D sum m/(P-r): roots of (P-r1)(P-r2) - D(m1(P-r2)+m2(P-r1))
        Pl = np.sort(np.roots([1, -(r1 + r2) - D, r1 * r2 + D * (mm[0] * r2 + mm[1] * r1)]).real)
        assert Pl[0] > D
        S = np.array([(mm / (Q - rr) ** 2).sum() for Q in Pl]); cl = (Pl - D) / (D * D * S * Pl)
        N = 1 - xs; ls = Pl * N / (Pl + n); c.update(mm=mm, rr=rr, Pl=Pl, cl=cl, ls=ls, q=q)
        c['zT'] = (cl * ls).sum(); assert abs(c['zT'] - (1 - xs - I)) < 1e-8 * max(c['zT'], 1e-9) + 1e-13
def U(c, x, a, y):
    """storage function divided by B = c_i J_i*; also returns admissibility"""
    e, v = a / c['as_'], y / c['ys']; k = c['kind']
    if k == 'd0': return Lfun(c, e / v, .5), True
    if k == 'B':
        z = 1 - x - a - y; A1 = c['mm'][0] * a + y; A2 = c['mm'][1] * a; D = c['de']; out = 0; ok = True
        for l in range(2):
            P = c['Pl'][l]; el = P / (P - D) * ((1 - D / (P - c['rr'][0])) * A1 + (1 - D / (P - c['rr'][1])) * A2 + z); nl = el / c['ls'][l]
            if nl.real <= 0: return 0, False
            out += D * c['cl'][l] * c['ls'][l] * (1 - c['xs']) / (P + c['n']) * H(nl)
        return out / c['Js'], True
    Q = -((x - c['xs']) + (a - c['as_']) + (y - c['ys'])) / c['I']; zs, d = c['zs'], c['d_']; z = zs + Q; b = c['b']
    if z.real <= 0: return 0, False
    if k == 'new':
        ze = z / zs; Z = v - 1 - c['eta'] * d * Q; M = 1 + c['be'] - c['c0'] * Z; q = max(1, c['be'])
        assert M.real > (x / c['xs']).real * (1 - 1e-9)
        sK = H(ze) if ze.real >= 1 else 1.5 * (ze * np.log(ze) - ze + 1) - ze * np.log(ze) ** 2 / 4
        s1 = (1 - c['th']) * sK + c['th'] * H(ze)
        S = c['k1'] * s1 / q * (variant != 'no1') + (1 if variant == 'nofac' else 1 + c['th'] * c['be']) * c['k2'] * (1 + c['be']) / c['c0'] * H(M / (1 + c['be'])) * (variant != 'no2')
        return S / c['G'], True
    nu, HH, P = c['nu_'], c['HH'], c['P']; full = lambda Q: Q - zs * np.log((zs + Q) / zs)
    if nu > 1: S = full(Q)
    elif Q.real > 0: S = HH * P / (1 + P) * (Q - np.log(1 + d * Q) / d)
    else:
        cc = b / (c['l'] * (1 + P)); S = cc * full(Q) if Q.real > -1 / d else cc * full(-1 / d) + full(Q) - full(-1 / d)
    return S / c['G'] + Lfun(c, e / v, 1 / (2 + c['l'] + zs)), True
def flow(cs, W, X):
    x, a, y = X; I = x * (W @ np.r_[a, y]); g = lambda k: np.array([c[k] for c in cs])
    return np.array([g('A') * (1 - x) - g('de') * (a + y) - I, I - g('r') * a, g('al') * a - g('g') * y])
def build(kinds, L):
    cs = [city(k, L) for k in kinds]; n = len(cs)
    for c in cs: prep(c, 1 / (1 + np.exp(rng.uniform(-L, L))))
    W = np.exp(rng.uniform(-3, 3, (n, 2 * n))); u = rng.random()
    if u < .25: W[:, n:] = 0
    elif u > .75: W[:, :n] = 0
    if n > 1 and rng.random() < .3:                              # only a ring, irreducible but sparse
        mask = np.roll(np.eye(n), 1, axis=1); W *= np.c_[mask, mask]
    g = lambda k: np.array([c[k] for c in cs]); st = np.r_[g('as_'), g('ys')]
    W *= (g('Js') / g('xs') / (W @ st))[:, None]
    bet = g('xs')[:, None] * W * st; R = (bet[:, :n] + bet[:, n:]) / g('Js')[:, None]
    A = np.vstack([R.T - np.eye(n), np.ones(n)]); B = np.linalg.lstsq(A, np.r_[np.zeros(n), 1], rcond=None)[0]
    ci = B / g('Js'); return cs, W, ci, B, ci @ bet[:, n:]
def V(cs, ci, B, Qy, X):
    x, a, y = X; t = []
    for i, c in enumerate(cs):
        u, ok = U(c, x[i], a[i], y[i])
        if not ok: return None
        t += [ci[i] * c['xs'] * H(x[i] / c['xs']), B[i] / c['r'] / 1 * c['r'] / c['Js'] * c['as_'] * H(a[i] / c['as_']), Qy[i] / c['g'] * H(y[i] / c['ys']), B[i] * u]
    return np.array(t)
if __name__ == '__main__':
    allk = ['new', 'A', 'd0', 'B']; modes = {'new only': ['new'], 'mixed': allk}
    for name, ks in modes.items():
        nets = bad = st = 0; worst = 9; tr = 0
        for k in range(int(sys.argv[3]) if len(sys.argv) > 3 else 1500):
            n = rng.integers(1, 5); kinds = list(rng.choice(ks, n)); kinds[0] = 'new'
            if name == 'mixed' and n == 1: kinds = [allk[rng.integers(1, 4)]]
            tally.update(kinds)
            cs, W, ci, B, Qy = build(kinds, rng.choice([1.5, 4])); hit = False; g = lambda k: np.array([c[k] for c in cs]); eq = np.array([g('xs'), g('as_'), g('ys')])
            assert abs(flow(cs, W, eq)).max() < 1e-9 * max(1, g('Js').max(), g('A').max()) * 10
            for j in range(40):
                X = eq * np.exp(rng.choice([.05, .4, 1.2, 3]) * rng.normal(size=(3, n))); X[0] = np.minimum(X[0], 1 - 1e-9 * rng.random(n)); F = flow(cs, W, X)
                h = 1e-150 / max(1, abs(F).max()); v = V(cs, ci, B, Qy, X + 1j * h * F)
                if v is None: continue
                d = v.imag / h; st += 1; q = d.sum() / abs(d).sum(); worst = min(worst, -q); hit |= q > 1e-9
                assert (v.real > -1e-9).all()
            nets += 1; bad += hit
        print(f"{name}{' '+variant if variant else ''}: {nets} networks, {st} states, networks with V'>0: {bad}, smallest -V'/scale {worst:.2e}; mixed-run city kinds {dict((str(a), b) for a, b in tally.items())}", flush=True)
