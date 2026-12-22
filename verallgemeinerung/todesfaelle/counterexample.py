"""Births proportional to N, infection by numbers: exact counterexample with two cities, plus an illustration by simulation.

x' = b N - mu x + de z - x f,  y' = x f - (ga+d+mu) y,  z' = ga y - (de+mu) z,  f_1 = in*y_1 + out*y_2, f_2 = out*y_1 + in*y_2
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

b, mu, d, ga, de = map(sp.Integer, (2, 1, 4, 1, 1))
x, y, z, total = sp.Integer(10), sp.Integer(4), sp.Integer(2), sp.Rational(3, 5)
kap, t = sp.symbols("kappa lambda")


def field(s, inn, out):
    x1, y1, z1, x2, y2, z2 = s
    res = []
    for X, Y, Z, F in ((x1, y1, z1, inn * y1 + out * y2), (x2, y2, z2, out * y1 + inn * y2)):
        res += [b * (X + Y + Z) - mu * X + de * Z - X * F, X * F - (ga + d + mu) * Y, ga * Y - (de + mu) * Z]
    return res


S = sp.symbols("x1 y1 z1 x2 y2 z2")
eq = dict(zip(S, (x, y, z) * 2))
for inn, out in ((0, total), (total / 4, 3 * total / 4), (3 * total / 4, total / 4)):
    F = sp.Matrix(field(S, inn, out))
    A = F.jacobian(S).subs(eq)
    poly = sp.Poly(A.charpoly(t).as_expr(), t)
    print(f"inside {inn}, outside {out}: equilibrium residual {list(F.subs(eq))}, "
          f"factors {[str(q.as_expr()) for q, _ in poly.factor_list()[1]]}, positive real roots {poly.count_roots(0, None)}, "
          f"largest real part {max(sp.re(r) for r in poly.nroots()):.4f}")
f = total * y
M = sp.Matrix([[b - mu - f, b - kap * x * total, b + de], [f, kap * x * total - (ga + d + mu), 0], [0, ga, -(de + mu)]])
print("antisymmetric mode: det =", sp.expand(M.det()), " with kappa = (inside-outside)/(inside+outside)")

fun = sp.lambdify([S], field(S, 0, total))
s0 = np.array([10, 4, 2, 10, 4, 2.0]) * [1, 1.001, 1, 1, 1, 1]
sol = solve_ivp(lambda t, q: np.array(fun(np.exp(q))) * np.exp(-q), (0, 60), np.log(s0), method="LSODA", rtol=1e-10, atol=1e-12,
                t_eval=[0, 5, 10, 15, 20, 30], events=None)
for tt, q in zip(sol.t, np.exp(sol.y.T)):
    print(f"t={tt:4.0f}  city 1 (x,y,z) = {q[:3].round(3)}  city 2 = {q[3:].round(3)}")
