"""Independent symbolic check of SATZ.md (pull request 90), written without using the author's programs.

U' is obtained by differentiating U along the model equations for (x, y, z); sympy does the differentiation.
Free parameters: gamma, delta, mu, d, i* and N* = 1; everything else follows from the equilibrium equations.
"""
import sympy as sp

x, y, z, F, R = sp.symbols("x y z F R", positive=True)
ga, de, mu, d, b, p, T = sp.symbols("gamma delta mu d b p T", positive=True)   # p = i*
N = x + y + z
s, i, rho = x / N, y / N, z / N
ok = []


def test(name, expr, expect=True):
    # logarithms are treated as independent symbols, the rest must vanish as a rational function
    expr = sp.expand_log(expr, force=True)
    logs = {l: sp.Dummy() for l in expr.atoms(sp.log)}
    good = sp.cancel(sp.together(expr.subs(logs))) == 0
    ok.append(good == expect)
    print("ok  " if good == expect else "FAIL", name, "" if expect else "(control, must not hold)", flush=True)


h = lambda t: t - 1 - sp.log(t)
G = lambda a, c: a - c - c * sp.log(a / c)


def setup(e, turnover, r):
    rs = ga * p / e
    ss = 1 - p - rs
    return rs, ss, r * p


# ---------- constant inflow, d > 0 ----------
e, r, nus = de + mu, ga + d + mu, mu + d * p
rs, ss, J = setup(e, nus, r)
La = nus                                                  # N* = 1
f = F * J / ss
X = (La - mu * x + de * z - x * f, x * f - r * y, ga * y - e * z)
D_ = lambda H: sum(sp.diff(H, v) * w for v, w in zip((x, y, z), X))
nu, S, Ss, g, gs = La / N, N + d / ga * z, 1 + d / ga * rs, ga + d * rho, ga + d * rs
L, dN = D_(S) / S, D_(N) / N
A, q = nu + de * rho, 1 / N
si, w, ka = s / ss, i / p, rho / rs
test("(1) s'", D_(s) - (nu * (1 - s) + de * rho - s * f + d * s * i))
test("(1) i'", D_(i) - (s * f - (ga + d + nu) * i + d * i**2))
test("(1) rho'", D_(rho) - (g * i - (de + nu) * rho))
test("(2) N'/N", dN - (nu - mu - d * i))
test("(2) L", L - (ga * (nu - mu) - e * d * rho) / g)
test("S' = La - mu S - (d delta/gamma) z", D_(S) - (La - mu * S - d * de / ga * z))
test("equilibrium J = nu* + delta rho* - mu s*", J - (nus + de * rs - mu * ss))
Sg = sp.Symbol("Sg", positive=True)
z0 = ga * (La - mu * Sg) / (d * de)
rho0 = ga * (La - mu * Sg) / (d * (e * Sg - La))
test("(3) rho_0 = z0/(S - d z0/gamma)", rho0 - z0 / (Sg - d / ga * z0))
test("(3) rho_0 = 1 at the stated S", rho0.subs(Sg, La * (ga + d) / (d * e + ga * mu)) - 1)
test("(3) rho_0(S*) = rho*", rho0.subs(Sg, Ss) - rs)
k0 = 1 + (nus - de * p) / e
Usmooth = G(s, ss) + G(i, p) + nus / d * G(N, 1) + nus * gs / (e * d) * G(S / Ss, 1)
integrand = (d * (rho - rs) + de * rs * (1 - rs / rho)) / g
dU = D_(Usmooth) + integrand * D_(rho) + k0 * (rs - R) * L          # R = rho_0(S)
net = J * ((F - sp.log(F)) - (w - sp.log(w))) - J * h(si * F / w)
D5 = (nus * (h(1 / si) + (1 - s) * (q - 1) * (1 / si - 1 / q)) + de * rs * (h(1 / si) + (1 - s) * (ka - 1) * (1 / si - 1 / ka))
      + mu * ss * h(si) + mu * nus * (1 - ss) / (d * p) * (q - 1)**2 / q + k0 * L * (R - rho))
test("(6) with (5)", dU - net + D5)
test("(6) with k0 + 1/10 in U only", dU + (rs - R) * L / 10 - net + D5, False)
D1 = J * sp.log(si) + A * (1 / si - 1) + mu * ss * (si - 1) - (rho - rs) * dN
D2 = J * sp.log(si) + A * (1 / si - 1) + mu * ss * (si - 1) - (rho - rs) * L
test("step 2, item 1 (D_1)", D_(G(s, ss) + G(i, p)) - net + D1)
test("step 2, item 2 (D_2)", D_(G(s, ss) + G(i, p)) + d * (rho - rs) / g * D_(rho) - net + D2)
D3 = (D2 - de * rs * (1 - 1 / ka) * D_(rho) / g + nus / d * (1 - 1 / q) * dN
      + (k0 * (R - rs) + nus * gs / (e * d) * (1 - S / Ss)) * L)
test("step 2, item 3 (D)", dU - net + D3)

# ---------- constant inflow, d = 0, N not at equilibrium (symbolic here, only 40 points in the pull request) ----------
r0, m0 = ga + mu, mu
rs, ss, J = setup(e, m0, r0)
f = F * J / ss
X = (mu - mu * x + de * z - x * f, x * f - r0 * y, ga * y - e * z)
nu = mu / N
si, w, ka, M = s / ss, i / p, rho / rs, nu - mu
net = J * ((F - sp.log(F)) - (w - sp.log(w))) - J * h(si * F / w)
D8 = (mu * h(1 / si) + de * rs * (h(1 / si) + (1 - s) * (ka - 1) * (1 / si - 1 / ka)) + mu * ss * h(si)
      + M * (1 / si - 1 - (1 - de * rs / ga) * (rho - rs)))
dU8 = D_(G(s, ss) + G(i, p) + de * rs / ga * G(rho, rs))
test("(6) with (8), d = 0", dU8 - net + D8)
test("(8) with the last term dropped", dU8 - net + D8 - M * (1 / si - 1 - (1 - de * rs / ga) * (rho - rs)), False)

# ---------- births b N, natural death rate mu (must cancel) ----------
m = b - d * p
e = de + m
rs = ga * p / e
ss = 1 - p - rs
J = (ga + d + m) * p
f = F * J / ss
X = (b * N - mu * x + de * z - x * f, x * f - (ga + d + mu) * y, ga * y - (de + mu) * z)
g = ga + d * rho
si, w, ka = s / ss, i / p, rho / rs
net = J * ((F - sp.log(F)) - (w - sp.log(w))) - J * h(si * F / w)
D9 = (b * h(1 / si) + de * rs * (h(1 / si) + (1 - s) * (ka - 1) * (1 / si - 1 / ka)) + m * ss * h(si)
      + d / g * (e - de * p) * (rho - rs)**2)
dU9 = D_(G(s, ss) + G(i, p)) + (d * (rho - rs) + de * rs * (1 - rs / rho)) / g * D_(rho)
test("(6) with (9), births", dU9 - net + D9)
test("(9) with e instead of e - delta i*", dU9 - net + D9 + d / g * de * p * (rho - rs)**2, False)
test("births: at the equilibrium rho' = 0", ga * p + d * rs * p - (de + b) * rs)
test("births: at the equilibrium s' = 0", b * (1 - ss) + de * rs - J + d * ss * p)

# ---------- step 4 and the lemma of section 6 ----------
c, Q, v = sp.symbols("c Q v", positive=True)              # c = 1/sqrt(sigma)
test("step 4: (q-1)(1/si-1/q) + (1-c)^2 is a square", (Q - 1) * (c**2 - 1 / Q) + (1 - c)**2 - (Q * c - 1)**2 / Q)
test("step 4: h(c^2) = (1-c)^2 + 2 h(c)", h(c**2) - (1 - c)**2 - 2 * h(c))
test("step 6: h(t) - t/2 + ln 2 = h(t/2)", h(v) - v / 2 + sp.log(2) - h(v / 2))
test("section 6: phi' = h(v)/v^2", sp.diff(h(1 / v) - h(v) / v, v) - h(v) / v**2)
test("section 6: d/dv [h(1/v) - h(v)] = -(v-1)^2/v^2", sp.diff(h(1 / v) - h(v), v) + (v - 1)**2 / v**2)

# ---------- section 5 ----------
n_ = sp.Symbol("nu", positive=True)
I = sp.Symbol("I", positive=True)
test("section 5: bound for i'", (1 - I) * (ga + d + mu) * I - (ga + d + n_) * I + d * I**2 + I * ((ga + mu) * I + n_ - mu))
print("all as expected:", all(ok), len(ok))
