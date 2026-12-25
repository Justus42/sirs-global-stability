"""Symbolic check of the identities used in BEWEIS.md (sympy)."""
import sympy as sp

s, q, i, e, lam, m, w, g, J = sp.symbols("s q i e lambda m w g J", positive=True)  # q = s*, e = i*, lam = lambda*
Ps, dPs, Hh = sp.symbols("Pi dPi H", real=True)
G = lambda x: x - 1 - sp.log(x)
zero = lambda x: sp.simplify(sp.expand_log(sp.expand(x), force=True)) == 0
u, n = s / q, i / e
ds, dq = -m * lam * s + w * (1 - s), -lam * q + w * (1 - q)
di, de = m * lam * s - g * i, lam * q - g * e
dS = sp.diff(q * G(s / q), s) * ds + sp.diff(q * G(s / q), q) * dq
dI = sp.diff(e * G(i / e), i) * di + sp.diff(e * G(i / e), e) * de
print("(3)", zero(dS - (-lam * q * G(u) - lam * q * (m - 1) * (u - 1) - w * q * G(u) - w * G(1 / u))))
print("(4)", zero(dI - (lam * q * (G(m * u) - G(m * u / n)) - g * e * G(n))))
print("(5)", zero(G(m * u) - G(m) - (m - 1) * (u - 1) - G(u)))
a = sp.symbols("a")
b, S, W = (sp.Function(x)(a) for x in ("b", "S", "W"))
Sp = -J * b * S + W * (1 - S)
print("(8)", sp.simplify((sp.diff(b, a) * S + b * Sp) + (J * b + W) * b * S - (sp.diff(b, a) * S + W * b)) == 0)
