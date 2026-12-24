"""PR 184, head a834e65: the two places where the report's numbers differ from the first reading.
1. Milder lethality, model C, second stage at most 1000 times as long, immunity at least 10 times as long: single points checked with eigenvalues of a large one-way ring
   and exactly rational rates, so that nothing depends on a search.   2. Section 7 with the report's start (1 % infected) and with 1 infected per million."""
from fractions import Fraction as Q
import numpy as np
from scipy.integrate import solve_ivp
from flint import acb, acb_poly, arb, ctx, fmpq
from response_search import resp
ctx.prec = 200


def ring(p, al, mu, dl, ga, F, m):
    """certified number of growing modes with wave number m/n = angle; ring of equal cities, model C, only the second stage infects.  Per city 4 numbers, x, a, y, z."""
    ka, r = 1 - p - al, 1 + mu
    rho, e = ga + mu, dl + mu
    a = F / r; y = al * a / rho; z = (ka * a + ga * y) / e; N = 1 + a + y + z
    f = lambda q: arb(fmpq(q.numerator, q.denominator))
    s = acb_poly([0, 1])
    A, Y, ez = s + f(r), s + f(rho), s + f(e)
    # unit J: a = 1/A, y = al/(A Y), z = (ka + ga al/Y)/(A ez), x = (-1 + dl z)/(s + mu);  J = F (x + phase * y/y0 - (x + a + y + z of the infecting city)/N * phase)
    D = A * Y * ez * (s + f(mu))
    zn = Y * f(ka) + f(ga * al)                             # z = zn/(A Y ez)
    xn = zn * f(dl) - A * Y * ez                            # x = xn/D
    an, yn, zz = Y * ez * (s + f(mu)), ez * (s + f(mu)) * f(al), zn * (s + f(mu))
    ph = acb(arb(2 * m.numerator) / m.denominator).exp_pi_i()
    P = D - (xn * f(F) + (yn * f(1 / y) - (xn + an + yn + zz) * f(1 / N)) * f(F) * ph)
    roots = P.roots()
    return sum(1 for q in roots if q.real > 0), all(q.real > 0 or q.real < 0 for q in roots), max(roots, key=lambda q: float(q.real.mid()))


print("1. deaths in the first stage 2 %, second stage 1000 x, immunity 10 x as long as the first stage")
g = (6.14e-6, 0., .1, .000121, .98 - .000121, .001, .02, 8.32e-7)
print("   point printed by the report's first version (head 7dbb044, there 1.005381): own response %.5f" % resp(*g, .00256)[1])
rates = dict(p=Q(2, 100), al=Q(121, 10 ** 6), mu=Q(6, 10 ** 6), dl=Q(1, 10), ga=Q(1, 1000), F=Q(256, 10 ** 5))
best = None
for k in range(1, 200):
    n, ok, w = ring(**rates, m=Q(k, 200))
    if n:
        best = best or []
        best.append((k, ok, w))
print("   ring of 200 cities, exact rational rates %s: wave numbers k = 1..199 with a growing mode: %s" % ({k: str(v) for k, v in rates.items()}, [b[0] for b in best] if best else None))
if best:
    k, ok, w = max(best, key=lambda b: float(b[2].real.mid()))
    print("   all signs decided there: %s; fastest: k = %d, eigenvalue %s" % (all(b[1] for b in best), k, w.str(5)))
    u = {k: float(v) for k, v in rates.items()}
    r, rho, e, F, ka = 1 + u["mu"], u["ga"] + u["mu"], u["dl"] + u["mu"], u["F"], 1 - u["p"] - u["al"]
    a0 = F / r; y0 = u["al"] * a0 / rho; N0 = 1 + a0 + y0 + (ka * a0 + u["ga"] * y0) / e
    J = F * np.array([1, 0, 0, 0]) + F * np.exp(2j * np.pi * k / 200) * (np.array([0, 0, 1 / y0, 0]) - np.ones(4) / N0)
    A = np.array([[-u["mu"], 0, 0, u["dl"]], [0, -r, 0, 0], [0, u["al"], -rho, 0], [0, ka, u["ga"], -e]]) + np.outer([-1, 1, 0, 0], J)
    print("   the same from the 4x4 matrix in floating point: %s" % max(np.linalg.eigvals(A), key=lambda q: q.real))
n0 = [ring(**{**rates, "p": Q(0), "al": Q(121, 10 ** 6)}, m=Q(k, 200))[0] for k in range(1, 200)]
print("   control, same rates without deaths in the first stage: growing modes", sum(n0))

print("2. model I, R0 = 3, vaccination .1: years until infected stay within 5 %")
MU, NU = 1 / 70, .1


def late(c, first):
    r, rho, e = c["al"] + c["ka"] + c["da"] + MU, c["ga"] + c["dy"] + MU, c["dl"] + MU
    X = 1 / (MU + NU - c["dl"] * NU / e)
    be = 3 / X / (1 / r + c["al"] / (r * rho))
    f = lambda t, u: [1 - (MU + NU) * u[0] + c["dl"] * u[3] - be * u[0] * (u[1] + u[2]), be * u[0] * (u[1] + u[2]) - r * u[1], c["al"] * u[1] - rho * u[2], c["ka"] * u[1] + c["ga"] * u[2] + NU * u[0] - e * u[3]]
    x = X / 3; q = c["al"] / rho; zq = (c["ka"] + c["ga"] * q) / e
    a = (1 - (MU + NU) * x + c["dl"] * NU * x / e) / (r - c["dl"] * zq)
    t = np.linspace(0, 500, 250001)
    s = solve_ivp(f, (0, 500), [X, first * X, 0, NU * X / e], "Radau", rtol=1e-8, atol=1e-11, t_eval=t).y
    return t[np.where(abs((s[1] + s[2]) / (a * (1 + q)) - 1) > .05)[0][-1]]


def city(first, ill, second, imm, d1, d2):
    r, h = 365 / first, 365 / second
    return dict(al=(1 - d1) * ill * r, ka=(1 - d1) * (1 - ill) * r, ga=(1 - d2) * h, da=d1 * r, dy=d2 * h, dl=1 / imm)


for nm, c in (("COVID-19 0.31 %", city(5, .6, 7, 1, 0, .00314 / .6)), ("COVID-19 age 90", city(5, .6, 7, 1, 0, .203 / .6)), ("cholera treated", city(3, .25, 7, 1, 0, .01)),
              ("cholera untreated", city(3, .25, 7, 1, 0, .5)), ("typhoid-like", city(28, .03, 3650, 2, .0249, 0))):
    off = dict(c, ka=c["ka"] + c["da"], ga=c["ga"] + c["dy"], da=0., dy=0.)
    print("   %-18s start 1 %%: %.1f (without deaths %.1f)   start 1 per million: %.1f (%.1f)" % (nm, late(c, .01), late(off, .01), late(c, 1e-6), late(off, 1e-6)))
