"""PR 184, model C: adversarial search for a response above 1 (then a large one-way ring is unstable).  Own transfer function.
a) deaths only in the second stage (the report found nothing);  b) milder lethality than in the report's table (branch of long second stages)."""
import sys
import numpy as np
from scipy.optimize import differential_evolution, minimize
W = 1j * np.exp(np.linspace(-14, 9, 260))


def resp(mu, nu, dl, al, ka, ga, da, dy, F):
    """responses of a/N and y/N (relative) to a relative change of the force of infection, model C"""
    r, rho, e = al + ka + mu + da, ga + mu + dy, dl + mu
    s = W
    # equilibrium with x = 1
    a = F / r; y = al * a / rho; z = (nu + ka * a + ga * y) / e; N = 1 + a + y + z
    A = 1 / (s + r); Y = al * A / (s + rho)                       # per unit J
    q = (s + mu + nu) - dl * nu / (s + e)
    X = (-1 + dl * (ka * A + ga * Y) / (s + e)) / q               # x per unit J
    Zt = (nu * X + ka * A + ga * Y) / (s + e)
    j = F / (1 - F * X)                                           # J per unit relative force: J = F(1 + x)...
    n = j * (X + A + Y + Zt) / N
    return abs(j * A / a - n).max(), abs(j * Y / y - n).max()


def second_only(p, k):
    q = np.exp(p)
    return -resp(q[0], q[1], q[2], q[3], q[4], q[5], 0., q[6], q[7])[k]


def lethal(q, p, L, M):
    mu, dl, ga, dy, F = np.exp(q[:5])
    ill = 1 / (1 + np.exp(-q[5]))
    return -resp(mu, 0., dl, (1 - p) * ill, (1 - p) * (1 - ill), ga, p, dy, F)[1]


if __name__ == "__main__":
    print("check: report's ring example, largest response %.5f (report 1.06366)" % resp(.05, 0., 30., .02, .1, 9., 30., .5, 2.5)[1])
    if sys.argv[1] == "second":
        for k in (0, 1):
            r = min((differential_evolution(second_only, [(-9, 9)] * 8, args=(k,), seed=s, popsize=14, maxiter=250, tol=1e-12) for s in range(4)), key=lambda r: r.fun)
            print("deaths only in the second stage, response of %s/N: largest %.8f at" % ("ay"[k], -r.fun), dict(zip(["mu", "nu", "dl", "al", "ka", "ga", "dy", "F"], np.exp(r.x).round(5))))
        c = differential_evolution(lambda p: -resp(*np.exp(p[:6]), np.exp(p[8]), np.exp(p[6]), np.exp(p[7]))[1], [(-9, 9)] * 9, seed=1, popsize=10, maxiter=120)
        print("control, deaths in both stages allowed: largest %.4f" % -c.fun)
    else:
        for L, M in ((10, 10), (100, 10), (1000, 10)):
            for p in (.005, .02, .05, .1, .2, .3, .5, .7):
                best = 0
                for ds in (1, 2):
                    # branch of the report: hardly anybody reaches the second stage, natural and second-stage deaths rare
                    box = [(-14, -7), (-9, -np.log(M)), (-np.log(L), -np.log(L) + 2), (-16, -6), (-9, 1), (-14, 0)]
                    r = differential_evolution(lethal, box, args=(p, L, M), seed=ds, popsize=10, maxiter=70, tol=1e-10)
                    best = max(best, -r.fun)
                print("second stage <= %4d x first, immunity >= %d x, deaths in the first stage %4.1f %%: largest response of y/N %.5f" % (L, M, 100 * p, best), flush=True)
