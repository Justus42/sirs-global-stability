"""Symbolic check of the algebra in BEWEIS.md (exact, sympy)."""
import sympy as sp

s, i, r, j, rho, lam, sig, g, w = sp.symbols("s i r j rho lam sigma g w", real=True)
# state: s + i + r = 1, perturbation: ds = -p, di = j, dr = rho, p = j + rho
p = j + rho
D = i - j
P = -p
ds = -lam * s + w * r
di = lam * s - g * i
dr = g * i - w * r
dj = lam * (sig * s - p) - g * j
drho = g * j - w * rho


def flow(f):
    return (sp.diff(f, s) * ds + sp.diff(f, i) * di + sp.diff(f, r) * dr
            + sp.diff(f, j) * dj + sp.diff(f, rho) * drho)


def zero(name, expr):
    ok = sp.simplify(sp.expand(expr)) == 0
    print("ok  " if ok else "FAIL", name)
    assert ok


zero("(2) D' = lam(s(1-sigma)+p) - g D", flow(D) - (lam * (s * (1 - sig) + p) - g * D))
zero("p' = lam(sigma s - p) - w rho", flow(p) - (lam * (sig * s - p) - w * rho))
W = 2 * s * D - p**2
kappa = -lam - g + w * (r + p) / s
source = (lam * (p**2 + 2 * s * (1 - sig) * (s + p)) + (2 * w - g) * p**2
          + w * P / s * (r * P + 2 * i * s - P**2))
zero("(6) W' = kappa W + source", flow(W) - kappa * W - source)
zero("(7) bracket at sigma = -1 is a square",
     (p**2 + 2 * s * (1 - sig) * (s + p)).subs(sig, -1) - (p + 2 * s)**2)
y = P / s
zero("(4) (ln s + y)'", flow(sp.log(s) + y)
     - (-lam * (1 + sig) + w / s * (r + rho - y * r)))
Y = sp.symbols("y", positive=True)
sub = {i: 1 - s - r}
zero("(5) rP + 2is - P^2 = s (r(y-2) + 2 - s(2+y^2))",
     (r * s * Y + 2 * (1 - s - r) * s - s**2 * Y**2) - s * (r * (Y - 2) + 2 - s * (2 + Y**2)))
zero("(5) derivative of (2+y^2)e^-y", sp.diff((2 + Y**2) * sp.exp(-Y), Y) + ((Y - 1)**2 + 1) * sp.exp(-Y))
# Theorem 2: lam = w beta, beta nondecreasing, sigma = 1, m = beta s + j
beta, bp = sp.symbols("beta betap", real=True)
m = beta * s + j
th2 = {lam: w * beta, sig: 1}
one = {s: 1 - i - r}
zero("(9) m' = beta' s + w beta (e + s) + g beta s - (w beta + g) m, e = r - rho",
     (flow(m).subs(th2) + bp * s
      - (bp * s + w * beta * (r - rho + s) + g * beta * s - (w * beta + g) * m)).subs(one))
zero("(9) p' = w m - w(beta + 1) p", (flow(p).subs(th2) - (w * m - w * (beta + 1) * p)).subs(one))
zero("(9) D' = w beta p - g D", (flow(D).subs(th2) - (w * beta * p - g * D)).subs(one))
zero("(9) e' = g D - w e", flow(r - rho) - (g * D - w * (r - rho)))
