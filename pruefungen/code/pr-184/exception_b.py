"""PR 184, model B: the report's single exception with deaths only in the second stage (response of a/N 1.17).  Only the first stage infects."""
import numpy as np
from versionb import shares
c = dict(b=.0811, mu=.0371, nu=0., dl=32.9, al=50.4, ka=.0219, ga=.0744, da=0., dy=9.63)
r = c["al"] + c["ka"] + c["b"]
old = None
for F in (.01, .1, 1, 3, 5, 6, 7, 7.47, 8, 9, 10, 12, 15, 20, 30, 100):
    u, g = shares(c, F)
    A = np.array([[c["b"] - c["mu"] - F, c["b"], c["b"], c["b"] + c["dl"]], [F, -(c["al"] + c["ka"] + c["mu"]), 0, 0], [0, c["al"], -(c["ga"] + c["mu"] + c["dy"]), 0], [0, c["ka"], c["ga"], -(c["dl"] + c["mu"])]])
    w = np.sort(np.linalg.eigvals(A).real)[::-1]
    print("F=%6.2f shares x a y z %s growth %.4f next eigenvalue %.4f  threshold number F/(r a) = %.4f" % (F, np.round(u, 5), w[0], w[1], F / (r * u[1])))

from scipy.integrate import solve_ivp
print("two equal cities that infect only each other, same rates, F=7.47 at the symmetric equilibrium (threshold number 3.62), numbers of people as shares")
u, g = shares(c, 7.47)
be = 7.47 / u[1]


def f(t, q):
    q = q.reshape(2, 4)
    q = q / q.sum(1, keepdims=True)
    out = []
    for i in (0, 1):
        x, a, y, z = q[i]
        J = be * x * q[1 - i][1]
        D = c["dy"] * y
        out += [c["b"] - (c["b"] - D) * x + c["dl"] * z - J, J - (c["al"] + c["ka"] + c["b"] - D) * a, c["al"] * a - (c["ga"] + c["b"] + c["dy"] - D) * y, c["ka"] * a + c["ga"] * y - (c["dl"] + c["b"] - D) * z]
    return out


for eps in (0, 1e-3, .5):
    v = np.r_[u * [1, 1 + eps, 1, 1], u]
    v[:4] /= v[:4].sum()
    for m in ("Radau", "LSODA"):
        s = solve_ivp(f, (0, 100), v, m, rtol=1e-10, atol=1e-13).y[:, -1]
        print("  start disturbed by %g, %s: shares after 100 time units, city 1 %s, city 2 %s" % (eps, m, np.round(s[:4], 4), np.round(s[4:], 4)))
