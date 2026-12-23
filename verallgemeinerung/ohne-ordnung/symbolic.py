"""Exact check (sympy) of the identities used in SATZ.md. A wrong coefficient must be noticed (last lines)."""
import sympy as sp

a, r, e, g, d, nu, eps, s = sp.symbols('a r e gamma delta nu epsilon s', positive=True)
q0, q1, q2, q3 = q = sp.symbols('xi0:4')
D = lambda f: sum(sp.diff(f, q[i]) * q[i + 1] for i in range(3))          # d/dt on (xi0, xi1, xi2)
zero = lambda f: sp.simplify(sp.expand(f)) == 0

L, M, k = r * e - g * d, a * e - d * nu, r + e
B = e * M + a * r**2 + g * d * (r + a + e)
Dp = sp.expand((s + r) * ((s + a) * (s + e) - d * nu))
c = [Dp.coeff(s, i) for i in range(4)]
J = sum(c[i] * q[i] for i in range(4))
X = -(q2 + k * q1 + L * q0)
Y = q2 + (a + e) * q1 + M * q0
Z = (g - nu) * q1 + (g * a - nu * r) * q0
print('open city: x, y, z solve the linear system:',
      zero(D(X) - (d * Z - a * X - J)), zero(D(Y) - (J - r * Y)), zero(D(Z) - (g * Y + nu * X - e * Z)))
S = (q2**2 / 2 + k * q2 * q1 + L * q2 * q0 + (c[2] * k + c[1] - L) * q1**2 / 2
     + (c[2] * L + c[0]) * q1 * q0 + (c[1] * L + c[0] * k) * q0**2 / 2)
rest = a * q2**2 + B * q1**2 + r * L * M * q0**2
print('open city: -J x = S\' + a xi2^2 + B xi1^2 + r L M xi0^2:', zero(-J * X - D(S) - rest))
Se = S - eps * (k * q1**2 + 2 * L * q1 * q0 + k * L * q0**2)
reste = (a - eps) * q2**2 + (B - eps * (r**2 + e**2 + 2 * g * d)) * q1**2 + (r * L * M - eps * L**2) * q0**2
print('open city: -J x - eps x^2 = S_eps\' + rest_eps:', zero(-J * X - eps * X**2 - D(Se) - reste))

Jc = q2 + (g + d + nu) * q1 + g * (d + nu) * q0                            # closed city: x + y + z = 1
Xc, Yc = -(q1 + (g + d) * q0), q1 + (d + nu) * q0
print('closed city: linear system:', zero(D(Xc) - (-(d + nu) * Xc - d * Yc - Jc)), zero(D(Yc) - (Jc - g * Yc)))
Sc = q1**2 / 2 + (g + d) * q1 * q0 + (g * (d + nu) + (g + d) * (g + d + nu)) * q0**2 / 2
print('closed city: -J x = S\' + nu xi1^2 + (g+d) g (d+nu) xi0^2:',
      zero(-Jc * Xc - D(Sc) - nu * q1**2 - (g + d) * g * (d + nu) * q0**2))
m = sp.symbols('muS muI muR', positive=True)
sub = {a: m[0] + nu, r: g + m[1], e: d + m[2]}
print('L =', sp.expand(L.subs(sub)), '  M =', sp.expand(M.subs(sub)))
print('nu = 0: B - a (r^2 + e^2 + 2 g d) =', sp.factor((B - a * (r**2 + e**2 + 2 * g * d)).subs(nu, 0)))
print('control, B without the term a r^2, must be False:', zero(-J * X - D(S) - rest + a * r**2 * q1**2))
