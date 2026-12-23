"""Second, different proof of the three corner inequalities in SATZ.md, section 5... (F_t and F_1), exact.

p(x_1..x_n) >= 0 on [0,1]^n if, after x_i = X_i/(1+X_i) and multiplication by (1+X_i)^deg, all coefficients are >= 0.
Strict if p is not zero there; the margin w^2/1000 is subtracted first, so F > 0 for w > 0.
Also compares the author's polynomials in certify.py with the formulas typed in from the text.
Usage: python3 charts.py PATH_TO_certify.py"""
import importlib.util, random, sys
import sympy as sp

w, e, t, k, X, Y, Z, s, d, P, g = sp.symbols('w e t k X Y Z s d P g')
Q = sp.Rational
v = 1 + Q(5, 2) * t * w
F = v * (1 - w) / e + e / v - 2 + w - t * w * (1 - e) + v * w**2 + 22 * (1 - t)**2 * w**2
F1 = F.subs(t, 1) - Q(13, 1000) * (1 - e)**2


def positive(poly, xs):
    p = sp.Poly(sp.expand(poly), *xs); big = [X, Y, Z][:len(xs)]; out = 0
    for mon, c in p.terms():
        term = c
        for m, x, b in zip(mon, xs, big): term *= b**m * (1 + b)**(p.degree(x) - m)
        out += term
    return min(sp.Poly(sp.expand(out), *big).coeffs())


ok = True
for name, expr, xs in [
        ('F_t, 1-e = k w', sp.cancel((F - w**2 / 1000).subs(e, 1 - k * w) * (1 - k * w) * v / w**2), (w, k, t)),
        ('F_t, w = k(1-e)', sp.cancel(((F - w**2 / 1000) * e * v).subs(w, k * (1 - e)) / (1 - e)**2), (e, k, t)),
        ('F_1 - 0.013(1-e)^2', sp.cancel((F1 - w**2 / 1000) * e * v.subs(t, 1)), (w, e)),
        ('control: v0 = 1, no v w^2', sp.cancel(((1 - w) / e + e - 2 + w - w * (1 - e)) * e), (w, e))]:
    assert sp.denom(expr).is_number
    c = positive(expr, xs); print(f'{name:26s} smallest coefficient {c}', 'proved' if c >= 0 else 'NOT proved')
    ok &= (c >= 0) != name.startswith('control')

# author's polynomials against the text, at random rational points
spec = importlib.util.spec_from_file_location('certify', sys.argv[1]); A = importlib.util.module_from_spec(spec); spec.loader.exec_module(A)
cl, rnd = A.claims(), random.Random(3)
r = lambda a=1, b=100: Q(rnd.randint(a, b), 100)
Phi = lambda g: (2 * g + 1) / (g + 1)**2


def text_disc(P, g, d):
    s, R0 = g * g, 1 + P; a, b, u = 1 / P, -d / P, s - 1
    Lam = 1 / ((1 + a) * (1 + b)); ww = 1 - s
    c2 = (a + b) / 2 + Phi(g) - 1 / (4 * Lam * s) - Lam * (a - b)**2 * s / 4
    A1, B1 = 1 - a * u, 1 - b * u; c = ww - s * Lam * (A1 + B1)
    return c2, c, c * A1 + Lam * A1 * B1 - ww - (1 - g)**2, Lam


def ratio(poly, xs, pt, val):        # author's numerator / text value = positive multiplier
    q = sp.expand(poly).subs(dict(zip(xs, pt)))
    return q / val


ratios = {}
for _ in range(40):
    P0, g0, d0 = 1 / r(), r(1, 99), r(0, 50)
    if d0 * Q(26, 10) > P0: continue
    c2, c, G, Lam = text_disc(P0, g0, d0); s0 = g0**2
    xs, _, alt, side = cl['disc, s<=1']
    pt = (1 / P0, g0, d0); D = 1 - d0 / P0; pos = (1 + 1 / P0) * D
    # author subtracts the margins s Phi/1000 and s/1000
    for poly, val in ((alt[0][0], (c2 - Phi(g0) / 1000) * s0 * 4 * pos * (g0 + 1)**2), (alt[1][0], c * pos), (alt[1][1], (G - s0 / 1000) * pos)):
        q = ratio(poly, xs, pt, val) if val else 1
        assert q > 0, q
        if val: ratios.setdefault(('s<=1', str(poly)[:40]), set()).add(q)
    g1 = 1 / r(5, 99)
    if g1**2 > 1 + P0: continue
    c2, *_ = text_disc(P0, g1, d0); xs, _, alt, side = cl['disc, s>=1']
    y0 = g1**2 / (1 + P0); h0 = 1 / g1; pt = (h0, y0, d0)
    mult = h0 * 4 * (1 + h0)**2 * (1 - (1 + d0) * y0 * h0**2) * (1 - y0 * h0**2)**2
    q = ratio(alt[0][0], xs, pt, (c2 - Phi(g1) / 1000) * g1**2 * mult); assert q > 0 and mult > 0
    ratios.setdefault(('s>=1', ''), set()).add(q)
    e0, t0 = r(1, 33), r(1, 99); xs, _, alt, side = cl['d <= 5/13 + 35/(52 T)']
    q1 = (1 + e0) * t0 * (1 - t0); val = Q(5, 13) + Q(35, 52) * e0 * (1 - e0 * (1 - t0) / t0) - q1 / (1 - q1)
    ratios.setdefault(('lemma 4', ''), set()).add(ratio(alt[1][0], xs, (e0, t0), val * t0 * (1 - q1)))
for key, val in ratios.items():
    print("author's polynomial = positive constant x text formula:", key[0], 'constants', val); ok &= len(val) == 1 and min(val) > 0
print('all ok' if ok else 'PROBLEM'); sys.exit(not ok)
