"""Exact symbolic checks of the formulas used in the proofs (sympy)."""
import sympy as sp

p, u, v, n, th, ph, m1, ep, D, lp, lu = sp.symbols("p u v n theta phi mu1 epsilon D lp lu", positive=True)   # lp = ln p, lu = ln u
f, fp = sp.symbols("f fp")
zero = lambda name, t: print(f"{name}: {'ok' if sp.simplify(sp.expand(t)) == 0 else 'FAILS'}")
x, ka, k = th * p, m1 / ep, u * lu - u + 1
rot = (1 - th) * u + th * p - n
E = lambda Pu, Pn: lp - u + u / p + Pu * rot + Pn * (m1 * (n - 1) + ep * (u - 1))

# reduction of the model to (n, u): x = x* p, y = y* v, z = z* u, eta = extra deaths of the immune
L, mu, de, ga, d, eta, X, Z, F = sp.symbols("L mu delta gamma d eta X Z F", positive=True)
e, r = de + mu + eta, ga + d + mu
Y = e * Z / ga
Lam = mu * X + r * Y - de * Z
g = ga * X / Z
T = ga + d + e + g
xd, yd, zd = Lam - mu * X * p + de * Z * u - F, F - r * Y * v, ga * Y * v - e * Z * u
S, Sd = X * p + Y * v + (1 + d / ga) * Z * u, xd + yd + (1 + d / ga) * zd
S0 = X + Y + (1 + d / ga) * Z
nn = (g * p + e * v + (ga + d) * u) / T
zero("n = S/S*", nn - S / S0)
zero("n'", Sd / S0 + T * (mu / T * (nn - 1) + (d * de + eta * (ga + d)) / T ** 2 * (u - 1)))
zero("u'", zd / Z + T * ((1 - g / T) * u + g / T * p - nn))
zero("(tau - psi) s' = (ga+d)(de+eta)/(d de + eta (ga+d))",
     (de + eta) / T * ((ga + d) / T) / ((d * de + eta * (ga + d)) / T ** 2) - (ga + d) * (de + eta) / (d * de + eta * (ga + d)))
zero("tau - psi = (de+eta)/T", 1 - g / T - (ga + d) / T - mu / T - (de + eta) / T)

# branch u > 1
nD = D + ep * f
B = fp * (u - ep * f) - (u - 1) - m1 * f
zero("E for u>1", E(fp / D, (1 - 1 / D) / ep).subs(n, nD)
     - (lp - 1 + u / p - fp + m1 * f + ka * (D - 1) ** 2 / D + B / D + x / D * fp * (1 - u / p)))
zero("E at D=x", (lp - 1 + u / p - fp + m1 * f + B / x + fp * (1 - u / p))
     - (lp - 1 + m1 * f + (1 + (1 - th) / th * B - (ep * fp + m1) * f) / p))
zero("B, logarithmic part", B.subs({fp: lu, f: k}) - k * (1 - ep * lu - m1))
s, Es = sp.symbols("s Es", positive=True)   # s = phi/eps, Es = exp(s)
zero("B, linear part", (s * (u - ph * u + ph / s * (Es - 1)) - (u - 1) - m1 * (s * u - Es + 1))
     - ((1 - ph - m1) * (s * u - Es + 1) + Es - u))
# branch u < 1
zero("E for u<1, n<1", E(lu / n, (1 - 1 / n) / ep - k / n ** 2)
     - (lp - 1 + u / p - lu + (k + x * lu * (1 - u / p)) / n + ka * (n - 1) ** 2 / n - k / n ** 2 * (m1 * (n - 1) + ep * (u - 1))))
zero("E for u<1, n<1 at n=x", (lp - 1 + u / p - lu + (k + x * lu * (1 - u / p)) / x) - (lp - 1 + u / p * (1 - lu) + k / x))
zero("E for u<1, n>1", E(lu, (1 - 1 / n) / ep) - (lp - u + u / p + lu * rot + (1 - 1 / n) * (u - 1) + ka * (n - 1) ** 2 / n))
# no deaths by the disease (eps = 0)
h = lambda r, lr: r - 1 - lr
xi = x / n
zero("E for eps=0", (lp - u + u / p + (1 - 1 / u) / n * rot + (1 - 1 / n) * (u - 1))
     - ((1 - xi) * (h(u / p, lu - lp) + h(1 / u, -lu)) + xi * h(1 / p, -lp)))

# Theorem 2: one city, shares
b, ys, zs = sp.symbols("b ys zs", positive=True)
xs = 1 - ys - zs
e2 = de + b
gam = (e2 - d * ys) * zs / ys
r0 = gam + d + b
J = (r0 - d * ys) * ys
Pp = (1 - ys * v - zs * u) / xs
lam = d * ys / e2
dz = gam * ys * v - e2 * zs * u + d * ys * v * zs * u
X1 = xs * Pp
city = (J * lp - (1 - 1 / Pp) * (b - b * X1 + de * zs * u + d * X1 * ys * v) - d * ys ** 2 * (v - 1) ** 2
        - (de * ys / e2 * (1 - 1 / u) + lam * (u - 1)) * dz)
claim = (b * h(1 / Pp, -lp) + (b - d * ys) * xs * h(Pp, lp)
         + de * zs * ((1 - X1) * (h(u / Pp, lu - lp) + h(1 / u, -lu)) + X1 * h(1 / Pp, -lp) - lam * ys * v * (u - 1) ** 2 / u)
         + lam * zs * (u - 1) ** 2 * (e2 - d * ys * v))
print("Theorem 2 formula:", "ok" if sp.cancel(sp.together(city - claim)) == 0 else "FAILS")
print("control, wrong weight detected:", sp.cancel(sp.together(city - claim + lam * zs * (u - 1) ** 2)) != 0)
