"""PR 184, model C: one-way ring, infection by y/N of the previous city.  Rates as in the report, F = 5/2.
1. certified eigenvalues: city polynomial with exact rational coefficients, root of unity and roots as balls (python-flint).
2. simulation with own right-hand side (Radau and DOP853), long run, from small and from large disturbances."""
import sys
import numpy as np
from flint import acb, acb_poly, arb, fmpq, ctx
from fractions import Fraction as Q
from scipy.integrate import solve_ivp
ctx.prec = 200
mu, dl, al, ka, ga, da, dy, F = Q(1, 20), Q(30), Q(1, 50), Q(1, 10), Q(9), Q(30), Q(1, 2), Q(5, 2)
r, rho, e = al + ka + mu + da, ga + mu + dy, dl + mu
# equilibrium scaled to x = 1
a = F / r; y = al * a / rho; z = (ka * a + ga * y) / e; N = 1 + a + y + z; L = mu + F - dl * z
print("equilibrium shares x,a,y,z:", [round(float(q / N), 6) for q in (1, a, y, z)], "deaths in the first stage %.2f %%" % (100 * float(da / r)))


def polydet(theta):
    """det(s - A - theta B) as acb_poly; theta = value of the previous city's factor"""
    q = lambda v: acb(fmpq(v.numerator, v.denominator))
    # disturbance of J: F dx + F (theta * (dy/y - dN/N))
    row = [q(F) - theta * q(F / N), -theta * q(F / N), theta * q(F / y - F / N), -theta * q(F / N)]
    A = [[q(-mu) - row[0], -row[1], -row[2], q(dl) - row[3]], [row[0], row[1] - q(r), row[2], row[3]],
         [q(Q(0)), q(al), q(-rho), q(Q(0))], [q(Q(0)), q(ka), q(ga), q(-e)]]
    S = [[acb_poly([-A[i][j], 1 if i == j else 0]) for j in range(4)] for i in range(4)]

    def det(M):
        if len(M) == 1:
            return M[0][0]
        t = acb_poly([0])
        for j in range(len(M)):
            t += (-1) ** j * M[0][j] * det([u[:j] + u[j + 1:] for u in M[1:]])
        return t
    return det(S)


def worst(n):
    best, cnt, ok = None, 0, True
    for k in range(n):
        for t in polydet(acb(arb(2 * k) / n).exp_pi_i()).roots():
            if t.real > 0:
                cnt += 1
            elif not t.real < 0:
                ok = False
            if best is None or float(t.real.mid()) > float(best.real.mid()):
                best = t
    return best, cnt, ok


for n in (1, 5, 9, 10, 20, 60):
    b, c, ok = worst(n)
    print("ring of %2d: certified eigenvalues with positive real part %d, all signs decided %s, rightmost %s" % (n, c, ok, b.str(8)))
if len(sys.argv) > 1:
    sys.exit()

par = [float(q) for q in (mu, dl, al, ka, ga, da, r, rho, e, L, F * N / y)]
eq = np.array([1, float(a), float(y), float(z)])


def sim(n, start, T, meth, tol):
    mu, dl, al, ka, ga, da, r, rho, e, L, be = par
    def f(t, u):
        x, a, y, z = u.reshape(4, n)
        p = y / (x + a + y + z)
        J = be * x * np.concatenate([p[-1:], p[:-1]])
        return np.concatenate([L - mu * x + dl * z - J, J - r * a, al * a - rho * y, ka * a + ga * y - e * z])
    return solve_ivp(f, (0, T), start, meth, rtol=tol, atol=1e-13, t_eval=np.arange(0, T, .01))


rng = np.random.default_rng(4)
for n, T in ((8, 120), (12, 400), (60, 250)):
    for nm, u in (("small noise", np.repeat(eq, n) * (1 + 1e-2 * rng.standard_normal(4 * n))),
                  ("one city infected", np.r_[np.full(n, 2.), np.where(np.arange(n) == 0, 1e-2, 0), np.zeros(2 * n)])):
        for meth, tol in (("LSODA", 1e-10), ("DOP853", 1e-8)):
            s = sim(n, u, T, meth, tol)
            Y = s.y[2 * n] / eq[2]
            out = []
            for lo, hi in ((.5, .625), (.625, .75), (.75, .875), (.875, 1)):
                v = Y[int(lo * len(Y)):int(hi * len(Y))]
                out.append("%.3f-%.3f" % (v.min(), v.max()))
            print("ring %2d, %-17s %-6s y/y* in city 1 in the four last eighths of %d: %s" % (n, nm, meth, T, "  ".join(out)))
