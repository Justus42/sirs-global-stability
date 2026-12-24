"""Exact checks (sympy) of the formulas in SATZ.md. Prints True for every line except the control."""
import sympy as sp
p, R, P, E, m, l, L, mu, k, be, s, e, j, xi, M, r, eps, sg, v, nu, M0 = sp.symbols(
    'p R P E m l L mu k beta s e j xi M r epsilon sigma v nu M0', positive=True)
z = lambda x: sp.simplify(sp.together(x)) == 0
ok = lambda name, x: print(name, z(x))

# section 3: transfer function
dl, ka, al, ga, et = sp.symbols('delta kappa alpha gamma eta', positive=True)
for name, sub in (('eta=0', {et: 0}), ('nu=0', {nu: 0})):
    N = (p + E) * (p + R) * (p + P) - dl * (ka * (p + P) + al * ga)
    A = sp.Matrix([[p + nu, 0, 0, -dl], [0, p + R, 0, 0], [0, -al, p + P, 0], [-nu, -ka, -ga, p + E]])
    x = A.LUsolve(sp.Matrix([-1, 1, 0, 0]))[0]
    ok('G, ' + name, (-1 / x - (p + R) * (p + P) * p * (p + E + nu) / N).subs(E, dl + et).subs(sub))

# section 5: partial fractions; m, l, L are the roots l1, l2, l3, their sum is E+R+P
con = {E: m + l + L - R - P}
NN = (p + m) * (p + l) * (p + L)
b = [q * (R - q) * (P - q) / sp.prod([o - q for o in (m, l, L) if o != q]) for q in (m, l, L)]
ok('G1', ((p + R) * (p + P) * p / NN - 1 + sum(bi / (p + q) for bi, q in zip(b, (m, l, L)))).subs(con))
c2, c3 = (b[i] * (q - E) * (q - m) / q for i, q in ((1, l), (2, L)))
ok('G0', ((p + R) * (p + P) * p * (p + E) / NN - p * (1 + c2 / ((p + m) * (p + l)) + c3 / ((p + m) * (p + L)))).subs(con))
A0 = R * P * E - m * l * L
ok('weights', (c2 * L + c3 * l - A0).subs(con))
Ym, Yl, g = (1 - m / (p + m) * v), (1 - l / (p + l) * v), v        # v = 1-s, s = 1-v
XI = 1 + k * (Ym - Yl) / (l - m)
MM0 = (l * Yl - m * Ym) / (l - m)
ok('xi', XI - 1 - k * p / ((p + m) * (p + l)) * v)
ok('M0-s', MM0 - (1 - v) - p ** 2 / ((p + m) * (p + l)) * v)
yl, ym = sp.symbols('y_l y_m')
dl_, dm_ = l * (s - yl) + mu * (1 - yl), m * (s - ym) + mu * (1 - ym)
X_, M_ = 1 + k * (ym - yl) / (l - m), (l * yl - m * ym) / (l - m)
ok("xi'", k * (dm_ - dl_) / (l - m) - (-k * (s - M_) - mu * (X_ - 1)))
ok("M0'", (l * dl_ - m * dm_) / (l - m) - ((l + m) * (s - M_) - l * m / k * (X_ - 1) - mu * (M_ - 1)))
ok('beta >= 1', ((l + m - be * k) * k / (l * m) - 1 / be).subs(be, l / k))
ok('beta <= 1', ((l + m - be * k) * k / (l * m) - 1).subs(be, (l + m - l * m / k) / k))
# storage: -S' = sigma B + W(B/q-(xi-1)) + mu(...)
S1, q, B = sp.symbols('S1 q B', real=True)
d = 1 + be
dxi = -k * B - mu * (xi - 1)
dM = (l * m / k) * (B / q - (xi - 1)) + be * 0 - mu * (M - d)
ok("M' ", ((l + m) * B - l * m / k * (xi - 1) - mu * (M - be * xi - 1) + be * dxi - dM).subs(q, l * m / (k * (l + m - be * k))))
ok("S' ", -(S1 / k * dxi + k / (l * m) * (1 - d / M) * dM) - (S1 * B + (d / M - 1) * (B / q - (xi - 1)) + mu * S1 * (xi - 1) / k
   + mu * k / (l * m) * (M - d) ** 2 / M))

# section 6
qq = R * (p + P) * (p + E) - dl * (ka * (p + P) + al * ga)
n1, n2 = sp.symbols('n1 n2', positive=True)
ok('A, elimination', (p + (R - dl * (ka * (p + P) + al * ga) / ((p + P) * (p + E))) - p) - qq / ((p + P) * (p + E)))
m1, m2 = n1 * (P - n1) * (E - n1) / (n2 - n1), n2 * (P - n2) * (E - n2) / (n1 - n2)
ok('A, partial fractions', p * (p + P) * (p + E) / ((p + n1) * (p + n2)) - (p + m1 / n1 + m2 / n2 - m1 / (p + n1) - m2 / (p + n2)))
h = lambda t: t - 1 - sp.log(t)
expr = sp.log(s) + j / s - j + h(j / e) - h(j / (s * e)) - (e - 1) * (1 / s - 1) - (j - e) * (1 / s - 1) * (1 - 1 / e)
ok('identity (8)', sp.expand_log(expr, force=True))
s1 = s + eps * (e - 1)
ok('1/s-1/s1', 1 / s - 1 / s1 - eps * (e - 1) / (s * s1))
so = sg - eps * v
prim = -sp.log(so) / eps - (sp.log(v) - sp.log(so)) / sg - v + sp.log(v)
ok('P', sp.diff(prim, v) - (1 / so - 1) * (1 - 1 / v))
Th = 1 / (eps * so) - (1 / sg ** 2) * (sp.log(v) - sp.log(so)) - 1 / (sg * so)
ok('Theta', sp.diff(Th, v) - (1 - 1 / v) / so ** 2)
ok('control, must be False:', 1 / s - 1 / s1 - eps * (e - 1) / s ** 2)
