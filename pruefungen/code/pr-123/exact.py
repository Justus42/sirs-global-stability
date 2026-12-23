"""Exact and interval checks for the review of pull request 123.  Written from the text only, no code of the author."""
from fractions import Fraction as F
import random
import sympy as sp
from mpmath import iv, mpf

random.seed(5)
# ---------- 1. births: table of section 1 (raw rates) against the converted conditions of section 3 ----------
def raw(al, ka, ga, nu, de, mu):
    Gam = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    a = ka >= ga and de * (ka - nu) <= Gam * (nu + mu + de)
    b = (ka < ga and ka <= nu and ka + de <= al + ga
         and (5 * de <= 6 * (nu + mu) or (de <= 2 * (nu + mu) and 50 * de <= al + ga + mu)))
    return a, b

def conv(al, k, g, n, de):
    m, Gam = al + g, g * (al + k) / (al + g)
    a = k >= g and de * (k - n) <= Gam * (n + de)
    b = k < g and k <= n and k + de <= m and (5 * de <= 6 * n or (de <= 2 * n and 50 * de <= m))
    return a, b

rnd = lambda zero=0.15: F(0) if random.random() < zero else F(random.randint(1, 60), random.randint(1, 60))
n = hit = 0
while n < 200000:
    al, ka, ga, nu, de, mu = rnd(0), rnd(), rnd(), rnd(), rnd(0) / random.choice([1, 1, 30]), rnd(0.3)
    if random.random() < 0.1:
        ga = ka
    if random.random() < 0.1:
        nu = ka
    if ga + mu == 0:
        continue
    r, c = raw(al, ka, ga, nu, de, mu), conv(al, ka + mu, ga + mu, nu + mu, de)
    assert r == c, (al, ka, ga, nu, de, mu)
    if ka == ga:
        assert r[0]                                     # "kappa = gamma is contained in (a)"
    if ka >= ga and nu >= ka:
        assert r[0]                                     # "contains kappa >= gamma with nu >= kappa"
    n, hit = n + 1, hit + any(r)
print("births: raw and converted conditions agree on %d rate sets, %d of them in (a) or (b)" % (n, hit))

# ---------- 2. medical example, unit: days ----------
for years in (2, 5):
    for mu in (F(0), F(1, 80 * 365)):
        r = raw(F(1, 5), F(0), F(1, 7), F(1, 365 * years), F(1, 365), mu)
        print("latent 5 d, infectious 7 d, immunity 1 y, vaccination every %d y, births %s: (a) %s, (b) %s" % (years, mu, *r))

# ---------- 3. linear part: kernel, equilibrium, H ----------
al, ka, g, nu, de, L, J = sp.symbols("al ka g nu de L J", positive=True)
A = sp.Matrix([[-(nu + de), -de, -de], [0, -(al + ka), 0], [0, al, -g]])      # x, a, y without J
e = sp.Matrix([-1, 1, 0])                                                      # J enters here
X = (L * sp.eye(3) - A).LUsolve(e)
G = al + g
Gam = g * (al + ka) / G
Kh = sp.together(-(X[0] + X[1] + X[2]) / X[0])                                 # z = -(x + a + y), quotient z/x
target = ((nu - ka) * (L + G) - G * (Gam - ka)) / (L**2 + (G + ka + de) * L + G * (Gam + de))
assert sp.simplify(Kh - target) == 0
H = Gam * (nu + de) / (Gam + de)
assert sp.simplify(nu - de * target.subs(L, 0) - H) == 0
x = sp.symbols("x", positive=True)
a_, y_ = J / (al + ka), al * J / (g * (al + ka))
Jst = sp.solve((nu + de) * (1 - x) - de * (a_ + y_) - J, J)[0]
assert sp.simplify(Jst - H * (1 / x - 1) * x) == 0
print("kernel K, H and J* = H P x* follow from the model (exact)")

# ---------- 4. constants of (b) in interval arithmetic ----------
iv.dps = 30
pi = iv.pi
rho = lambda eta: 4 * iv.cos(eta) ** 2 * iv.exp(-2 * eta * iv.cos(2 * eta) / iv.sin(2 * eta))
eps = lambda T: 2 * T * iv.exp(-pi * T / 2) / (1 - iv.exp(-pi * T))
# arctan(1/5) by its alternating series, enclosed
s = iv.mpf(0)
for k in range(12):
    s += iv.mpf((-1) ** k) / ((2 * k + 1) * iv.mpf(5) ** (2 * k + 1))
eta5 = s + iv.mpf([-1, 1]) / (25 * iv.mpf(5) ** 25)
r3, r5, e3, e5 = rho(pi / 6), rho(eta5), eps(iv.sqrt(3)), eps(iv.mpf(5))
assert r3.b < mpf("1.64") and r5.b < mpf("1.4915") and e3.b < mpf("0.2291") and e5.b < mpf("0.0039")
assert ((r3 - 1) * iv.mpf(6) / 5).b < (1 - e3).a and ((r5 - 1) * 2).b < (1 - e5).a
assert (4 / iv.e).b < mpf("1.5")
print("constants of (b) enclosed: rho(sqrt 3) = %.5f, rho(5) = %.5f, eps(sqrt 3) = %.5f, eps(5) = %.5f, both final inequalities hold"
      % tuple(float(v.mid) for v in (r3, r5, e3, e5)))

# ---------- 5. Lemma 2, last step, and Lemma 1, identity, exact ----------
y = sp.symbols("y", positive=True)
bound_a = 1 - 1 / y**2 + 2 * (1 / y - y)
Fv = (1 - y**2) ** 2 / (2 * y**2)
assert sp.simplify(bound_a + Fv - (1 - y**2) / y + (1 - y**2) * (1 - y) ** 2 / (2 * y**2)) == 0
s, rh, b = sp.symbols("s rho b", positive=True)
h = lambda q: q - 1 - sp.log(q)
P, t = 1 / b - 1, 1 / b - rh * (1 / b - 1)
full = P * h(1 / s) + (1 - 1 / s) * (t - 1) + P * b * sp.log(rh) * (s - t)
Phi = sp.log(s) + rh / s - rh + sp.log(rh) * (b * s + (1 - b) * rh - 1)
assert sp.simplify(sp.expand_log(sp.expand(full - P * Phi), force=True)) == 0
assert sp.diff(Phi, b, 2) == 0
print("Lemma 1: left minus right side = P Phi, Phi affine in 1/R.  Lemma 2: last step (exact)")
