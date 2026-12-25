"""Independent checks for pruefungen/pr-257.md (Chen and Wu 2026, system (1.3)). Exact rationals unless marked.

Written from the paper, without using verallgemeinerung/zwei-varianten/code/chen_wu.py.
"""
import sympy as sp

R = sp.Rational
X = sp.symbols("S1 I1 J1 S2 I2 J2", real=True)


def field(p, x):
    """System (1.3). p[c] = (value in patch 1, value in patch 2); m[k] = (m12, m21); e = (e12, e21)."""
    S, I, J = (x[0], x[3]), (x[1], x[4]), (x[2], x[5])
    out = []
    for i in (0, 1):
        o = 1 - i
        def flow(kind, Y, loss):
            into, away = p[kind][i], p[kind][o]     # into patch i+1 / out of it
            return into * (1 - loss[i]) * Y[o] - away * Y[i]
        out += [
            p["Lam"][i] - p["bI"][i] * S[i] * I[i] - p["bJ"][i] * S[i] * J[i] - p["d"][i] * S[i] + flow("mS", S, p["eS"]),
            p["bI"][i] * S[i] * I[i] - p["kI"][i] * I[i] + flow("mI", I, p["e"]),
            p["bJ"][i] * S[i] * J[i] - p["kJ"][i] * J[i] + flow("mJ", J, p["e"]),
        ]
    return [sp.expand(f) for f in out]


def base(**kw):
    p = dict(Lam=(2, 2), d=(1, 1), bI=(3, 3), bJ=(3, 3), kI=(2, 2), kJ=(2, 2), mS=(0, 0), mI=(1, 1), mJ=(1, 1),
             eS=(0, 0), e=(0, 0))
    p.update(kw)
    return {k: tuple(R(v) for v in t) for k, t in p.items()}


def line(name, p, at, direction):
    """All points at + t * direction are equilibria."""
    t = sp.symbols("t")
    pt = [R(a) + t * R(b) for a, b in zip(at, direction)]
    assert all(sp.expand(f) == 0 for f in field(p, pt)), name
    print(f"{name}: every point {pt} is an equilibrium")


# A. Theorem 4, identical strains (example of the pull request)
p = base(e=(R(1, 10), R(1, 10)))
T = R(13, 21)
line("A Theorem 4", p, (R(7, 10), T, 0, R(7, 10), T, 0), (0, -1, 1, 0, -1, 1))

# A2. Theorem 4 with different strains: beta^J = 2 beta^I in both patches, J is removed twice as fast
p = base(bJ=(6, 6), kJ=(4, 4), mI=(1, 1), mJ=(1, 1))
line("A2 Theorem 4, different strains", p, (R(2, 3), R(2, 3), 0, R(2, 3), R(2, 3), 0), (0, -2, 1, 0, -2, 1))

# A3. Theorem 4, equal beta^J / beta^I in both patches but m21/m12 different (author's objection to finding 2)
a, b = sp.symbols("a b")
pA3 = base(Lam=(5, 7), bI=(2, 2), bJ=(2, 2), mI=(1, 1), mJ=(1, 2))
E3 = [1, 1, 1, 1, 1, 2]
assert all(f == 0 for f in field(pA3, [R(v) for v in E3]))
flux = [pA3[k][0] * E3[c + 3] / (pA3[k][1] * E3[c]) for k, c in (("mI", 1), ("mJ", 2))]
assert flux[0] == flux[1]       # the flux-balance relation of Theorem 4 (no migration of susceptibles)
# L' = 0 leaves S = S*, I = a I*, J = b J*; the S equations must then force a = b = 1
rest = field(pA3, [1, a, b, 1, a, 2 * b])
print("A3 Theorem 4, equal beta ratios, different migration: flux ratios", flux, " remaining", sp.solve(rest, [a, b], dict=True))
# general: with the flux balance, the determinant of the S equations in (a, b) in terms of rates only
b1I, b2I, b1J, b2J, m12I, m21I, m12J, m21J, I1, J1, c = sp.symbols("b1I b2I b1J b2J m12I m21I m12J m21J I1 J1 c", positive=True)
I2, J2 = c * m21I / m12I * I1, c * m21J / m12J * J1
det = b1I * I1 * b2J * J2 - b2I * I2 * b1J * J1
assert sp.simplify(det - c * I1 * J1 * (b1I * b2J * m21J * m12I - b2I * b1J * m21I * m12J) / (m12I * m12J)) == 0
print("A3 determinant is c I1 J1 / (m12I m12J) times (b1I b2J m21J m12I - b2I b1J m21I m12J)")

# B. Theorem 1 case (2) (example of the pull request)
p = base(mJ=(2, 2))
line("B Theorem 1 (2)", p, (R(2, 3), R(2, 3), 0, R(2, 3), R(2, 3), 0), (0, -1, 1, 0, -1, 1))

# C. Theorem 1 case (1) and Corollary 2.1: m12^I = m12^J = 1, m21^J = 1/2 < m21^I = 1 = m*
p = base(Lam=(3, 3), bI=(2, 2), kI=(2, 2), bJ=(2, 4), kJ=(2, 4), mI=(1, 1), mJ=(1, R(1, 2)))
E1 = (1, 1, 0, 1, 1, 0)
assert all(f == 0 for f in field(p, [R(v) for v in E1]))
assert all((p["bJ"][i] - p["bI"][i]) * 1 + p["kI"][i] - p["kJ"][i] == 0 for i in (0, 1))   # (H1), equality
line("C Corollary 2.1", p, E1, (0, -2, 2, 0, -2, 1))

# D. Theorem 3: local reproduction numbers of I largest and > 1 in both patches, but E1 does not exist
def theorem3(p):
    a = p["mS"]
    det = (p["d"][0] + a[1]) * (p["d"][1] + a[0]) - a[0] * a[1] * (1 - p["eS"][0]) * (1 - p["eS"][1])
    S0 = ((p["Lam"][0] * (p["d"][1] + a[0]) + p["Lam"][1] * a[0] * (1 - p["eS"][0])) / det,
          (p["Lam"][1] * (p["d"][0] + a[1]) + p["Lam"][0] * a[1] * (1 - p["eS"][1])) / det)
    RI = tuple(p["bI"][i] * S0[i] / p["kI"][i] for i in (0, 1))
    RJ = tuple(p["bJ"][i] * S0[i] / p["kJ"][i] for i in (0, 1))
    Ss = tuple(p["kI"][i] / p["bI"][i] for i in (0, 1))
    Is = ((p["Lam"][0] - (p["d"][0] + a[1]) * Ss[0] + a[0] * (1 - p["eS"][0]) * Ss[1]) / p["kI"][0],
          (p["Lam"][1] - (p["d"][1] + a[0]) * Ss[1] + a[1] * (1 - p["eS"][1]) * Ss[0]) / p["kI"][1])
    return S0, RI, RJ, Ss, Is


p = base(Lam=(2, 2), bI=(4, 4), kI=(2, 2), bJ=(3, 3), kJ=(2, 2), mS=(1, 6), mI=(0, 0), mJ=(0, 0))
S0, RI, RJ, Ss, Is = theorem3(p)
print("D Theorem 3: S0 =", S0, " R^I =", RI, " R^J =", RJ, " forced S* =", Ss, " forced I* =", Is)
assert min(RI) > 1 and all(RI[i] > RJ[i] for i in (0, 1)) and min(Is) < 0
# the state the solutions can go to: strain I only in patch 2
sol = sp.solve([f for f in (field(p, [X[0], 0, 0, Ss[1], X[4], 0])[k] for k in (0, 3))], [X[0], X[4]], dict=True)[0]
pt = [sol[X[0]], 0, 0, Ss[1], sol[X[4]], 0]
assert all(f == 0 for f in field(p, pt))
J = sp.Matrix(field(p, X)).jacobian(X).subs(dict(zip(X, pt)))
print("D boundary state", pt, "eigenvalues", [sp.N(z, 6) for z in J.eigenvals()])
D = (p, pt)

# E. Example D of the repository, once with waning immunity, once with births and lifelong immunity
W = sp.Matrix([[3, 1, 1], [0, 2, 4], [3, 0, 1]])
M = sp.Matrix([[2, 6, 0], [0, 5, 2], [1, 0, 0]])
x0, dl = sp.Matrix([R(1, 6), R(1, 6), R(1, 3)]), R(1, 100)
x, u, v, q = (sp.Matrix(sp.symbols(f"{c}1:4")) for c in "xuvq")
lam = sp.symbols("lam")
for births in (False, True):
    fu, fv = W * u, M * v
    inf = sp.Matrix([x[i] * (fu[i] + fv[i]) for i in range(3)])
    du = sp.Matrix([x[i] * fu[i] - u[i] for i in range(3)])
    dv = sp.Matrix([x[i] * fv[i] - v[i] for i in range(3)])
    if births:      # births = deaths = dl, recovery 1 - dl, immunity for life, immune q written out
        dx = sp.Matrix([dl - dl * x[i] - inf[i] for i in range(3)])
        dq = sp.Matrix([(1 - dl) * (u[i] + v[i]) - dl * q[i] for i in range(3)])
        c = R(1, 1200)
    else:           # recovery 1, immunity lost at rate dl
        dx = sp.Matrix([dl * q[i] - inf[i] for i in range(3)])
        dq = sp.Matrix([u[i] + v[i] - dl * q[i] for i in range(3)])
        c = R(1, 1212)
    u0, v0 = c * sp.Matrix([4, 6, 6]), c * sp.Matrix([6, 4, 2])
    q0 = sp.Matrix([1 - x0[i] - u0[i] - v0[i] for i in range(3)])
    z, z0 = list(x) + list(u) + list(v) + list(q), list(x0) + list(u0) + list(v0) + list(q0)
    F = sp.Matrix(list(dx) + list(du) + list(dv) + list(dq))
    sub = dict(zip(z, z0))
    assert F.subs(sub) == sp.zeros(12, 1) and min(z0) > 0
    P = sp.Poly(F.jacobian(z).subs(sub).charpoly(lam).as_expr(), lam)
    # remove the conserved city sizes (eigenvalue 0) or their decay (eigenvalue -dl), three times each
    root = -dl if births else 0
    for _ in range(3):
        P, rem = sp.div(P, sp.Poly(lam - root, lam))
        assert rem.is_zero
    # Routh table with exact fractions: number of sign changes = number of roots with positive real part
    a = P.all_coeffs()
    rows = [a[0::2], a[1::2]]
    rows[1] += [0] * (len(rows[0]) - len(rows[1]))
    while len(rows) < len(a):
        r0, r1 = rows[-2], rows[-1]
        assert r1[0] != 0
        rows.append([(r1[0] * r0[k + 1] - r0[0] * r1[k + 1]) / r1[0] for k in range(len(r0) - 1)] + [0])
    first = [r[0] for r in rows]
    changes = sum(1 for k in range(len(first) - 1) if first[k] * first[k + 1] < 0)
    top = sorted(P.nroots(n=20, maxsteps=200), key=lambda w: -sp.re(w))[:3]
    print("E births" if births else "E waning", ": degree", P.degree(), " sign changes (exact)", changes,
          " leading roots", [sp.N(w, 9) for w in top])
    assert changes == 2

# F. floating point: where solutions go in C and D
import numpy as np
from scipy.integrate import solve_ivp


def run(p, start, T):
    f = sp.lambdify(X, field(p, X))
    s = solve_ivp(lambda t, y: f(*y), (0, T), start, method="LSODA", rtol=1e-10, atol=1e-13)
    return np.round(s.y[:, -1], 6)


pC = base(Lam=(3, 3), bI=(2, 2), kI=(2, 2), bJ=(2, 4), kJ=(2, 4), mI=(1, 1), mJ=(1, R(1, 2)))
for st in ([1, .5, .5, 1, .5, .5], [1, .9, .1, 1, .9, .1]):
    print("F float, C from", st, "to", run(pC, st, 400))
for st in ([.5, .5, .5, .5, .5, .5], [.7, .9, .01, 1, .1, .01]):
    print("F float, D from", st, "to", run(D[0], st, 400))
for st in ([1, .5, .5, 1, .5, .5], [2, .1, 3, .5, 2, .1]):
    print("F float, A3 from", st, "to", run(pA3, st, 400))
# control: a case where Theorem 3 applies with E1 (weak movement of the susceptible)
pK = base(Lam=(2, 2), bI=(4, 4), kI=(2, 2), bJ=(3, 3), kJ=(2, 2), mS=(R(1, 10), R(1, 10)), mI=(0, 0), mJ=(0, 0))
print("F control: forced I* =", theorem3(pK)[4], "run", run(pK, [.5] * 6, 400))
