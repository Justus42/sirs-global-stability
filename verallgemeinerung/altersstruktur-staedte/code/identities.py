"""Symbolic check of the algebra in BEWEIS.md, sections 3 and 6 (exact, sympy).

State of one city inside a cohort: numbers s, i, r (total N = s + i + r, not normalised), perturbation
ds = -p, di = j, dr = rho, p = j + rho.  mu is the natural death rate.
"""
import sympy as sp

s, i, r, j, rho, lam, sig, g, w, mu = sp.symbols("s i r j rho lam sigma g w mu", real=True)
p, D, N, P = j + rho, i - j, s + i + r, -(j + rho)
rate = {s: -lam * s + w * r - mu * s, i: lam * s - g * i - mu * i, r: g * i - w * r - mu * r,
        j: lam * (sig * s - p) - g * j - mu * j, rho: g * j - w * rho - mu * rho}


def flow(f):
    return sum(sp.diff(f, v) * e for v, e in rate.items())


def zero(name, expr):
    assert sp.simplify(sp.expand(expr)) == 0, name
    print("ok  ", name)


zero("(2) D' = lam (s(1-sigma)+p) - (g+mu) D", flow(D) - (lam * (s * (1 - sig) + p) - (g + mu) * D))
zero("    N' = -mu N", flow(N) + mu * N)
U = D - P**2 / (2 * s)
X = (lam * (p**2 + 2 * s * (1 - sig) * (s + p)) + (2 * w - g) * p**2
     + w * P / s * (r * P + 2 * i * s - P**2))
zero("(4) U' = -(g + mu + wP/s) U + X/(2s)   (p < 0)", flow(U) + (g + mu + w * P / s) * U - X / (2 * s))
B = s * sp.exp(P / s)
zero("(5) (s e^{P/s})' + mu s e^{P/s} = e^{P/s} (-lam s(1+sigma) + w(2r - rP/s) - w(r - rho))",
     flow(B) + mu * B - sp.exp(P / s) * (-lam * s * (1 + sig) + w * (2 * r - r * P / s) - w * (r - rho)))
Y, S, Q = sp.symbols("y S Q", positive=True)
zero("(6) rP + 2is - P^2 = s (r(y-2) + 2N - s(2+y^2)),  P = ys",
     (r * S * Y + 2 * (Q - S - r) * S - S**2 * Y**2) - S * (r * (Y - 2) + 2 * Q - S * (2 + Y**2)))
zero("    d/dy (2+y^2)e^-y = -((y-1)^2+1)e^-y", sp.diff((2 + Y**2) * sp.exp(-Y), Y) + ((Y - 1)**2 + 1) * sp.exp(-Y))
for name, G in (("P^2/(2s)", Q**2 / (2 * S)), ("s e^{P/s}", S * sp.exp(Q / S))):
    H = sp.hessian(G, (S, Q))
    zero(f"{name}: degree 1 homogeneous", S * sp.diff(G, S) + Q * sp.diff(G, Q) - G)
    zero(f"{name}: Hessian has determinant 0", H.det())
    print("     trace of Hessian:", sp.factor(sp.simplify(H.trace())), "> 0, so convex")

# Section 6: lifelong immunity, constant rates b = 1, g, w = 0
J, a, G0 = sp.symbols("J a g", positive=True)
I = J * (sp.exp(-J * a) - sp.exp(-G0 * a)) / (G0 - J)
zero("(10) i solves i' = J e^{-Ja} - g i", sp.diff(I, a) - J * sp.exp(-J * a) + G0 * I)
el = J * sp.diff(I, J) / I
zero("(11) elasticity = g/(g-J) - Ja/(1 - e^{-(g-J)a})",
     el - (G0 / (G0 - J) - J * a / (1 - sp.exp(-(G0 - J) * a))))
