"""PR 182: where 'every wave is lower than the one before' stops being true, and how reciprocal coupling at 1 % behaves in a chain.  Own code."""
import numpy as np
from scipy.integrate import solve_ivp
from one_city import model, run, Y
rng = np.random.default_rng(5)

print("== one city, vaccine protection longer than protection after infection, start with many vaccinated")
best = None
cnt = tot = 0
for _ in range(250):
    R, d, im, fac = rng.uniform(1.5, 9), rng.uniform(3, 14), rng.uniform(100, 1500), rng.uniform(2, 10)
    q = rng.choice([0, rng.uniform(0, .5)])
    par, eq, e = model(R, d, im, q * (R - 1) / (im * fac), im * fac)
    i0, v0 = 10 ** rng.uniform(-5, -2), rng.uniform(.1, 1 - 1.05 / R)
    s, P, L = run(par, [1 - i0 - v0, np.log(i0), 0, v0], 12 * im, 1e-9)
    p = P[1]
    if len(p) < 2:
        continue
    tot += 1
    r = (p[1:] / p[:-1]).max()
    cnt += r > 1.001
    if best is None or r > best[0]:
        best = (r, R, d, im, fac, q, v0, i0)
print("runs %d, with a later peak more than 0.1 %% higher than the one before: %d; best (ratio,R0,days,imm,fac,q,v0,i0)" % (tot, cnt), np.round(best, 5))
for R, d, im, fac, q, v0, i0 in ((3, 7, Y, 5, 0, .6, 1e-3), (3, 7, Y, 5, .3, .6, 1e-3), (8.2, 7, 3.2 * Y, 5, .5, .85, 1e-4)):
    par, eq, e = model(R, d, im, q * (R - 1) / (im * fac), im * fac)
    for tol in (1e-9, 1e-11):
        s, P, L = run(par, [1 - i0 - v0, np.log(i0), 0, v0], 12 * Y, tol)
        print("R0=%.1f, vaccinated at start %.0f %%, q=%.1f: peaks %% %s | days %s | equilibrium %.3f" % (R, 100 * v0, q, " ".join("%.4f" % (100 * p) for p in P[1][:7]), " ".join("%.0f" % t for t in P[0][:7]), 100 * eq[1]))

print("\n== latent stage (E -> I, only I infectious): total infected E+I peaks where x = 1/R0; start E = 0, I = 1.02 (E*+I*), x slightly above 1/R0")
def seir(R, tE, tI, im, nu, u0, T):
    a, g, de = 1 / tE, 1 / tI, 1 / im
    def f(t, u):
        x, E, I = u
        return [de * (1 - x - E - I) - nu * x - R * g * x * I, R * g * x * I - a * E, a * E - g * I]
    s = solve_ivp(f, (0, T), u0, "DOP853", rtol=1e-11, atol=1e-14, dense_output=True)
    t = np.linspace(0, T, 200001)
    x, E, I = s.sol(t)
    k = np.where((x[:-1] > 1 / R) & (x[1:] <= 1 / R))[0]
    return t[k], (E + I)[k], I[k]
for R, tE, tI, im, nu, dx in ((3, 3.5, 3.5, Y, 0, 3e-4), (8.2, 3.5, 3.5, 3.2 * Y, 0, 3e-4), (8.2, 3.5, 3.5, 20 * Y, 0, 1e-4)):
    j = (1 / im * (1 - 1 / R) - nu / R) / (1 + (tE + tI) / im)
    tot = j * (tE + tI)
    t, p, i = seir(R, tE, tI, im, nu, [1 / R + dx, 0, 1.02 * tot], 5 * Y)
    print("R0=%.1f nu=%.4f/day: E+I in units of the equilibrium at successive peaks: %s  (days %s)" % (R, nu, " ".join("%.4f" % (q / tot) for q in p[:5]), " ".join("%.1f" % q for q in t[:5])))


def net(W, ga, de, y0, T):
    n = len(ga)
    def f(t, u):
        y, z = np.exp(u[:n]), u[n:]
        return np.r_[(1 - y - z) * (W @ y) / y - ga, ga * y - de * z]
    return solve_ivp(f, (0, T), np.r_[np.log(y0), np.zeros(n)], "LSODA", rtol=1e-9, atol=1e-11, t_eval=np.arange(0, T, .5))

print("\n== network, reciprocal contacts, first case in the SMALL city: total over both cities")
N = np.array([.05, .95])
for eps in (1e-6, 1e-4, 1e-3, 1e-2):
    C = (1 - eps) * np.diag(N) + eps * np.outer(N, N)
    W = C / N[:, None] * 3 / 7
    s = net(W, np.full(2, 1 / 7), np.full(2, 1 / Y), np.array([1e-6 / .05, 1e-14]), 2 * Y)
    tot = N @ np.exp(s.y[:2])
    k = np.where((tot[1:-1] > tot[:-2]) & (tot[1:-1] >= tot[2:]))[0] + 1
    print("eps=%.0e peaks of the total %%: %s (days %s)" % (eps, " ".join("%.2f" % (100 * p) for p in tot[k][:5]), " ".join("%.0f" % p for p in s.t[k][:5])))

print("\n== equal cities, R0=3, 7 days, 1 year, 1 % resp. 10 % of contacts outside, first case in city 1: everyone mixes / only neighbours in a chain")
for n in (10, 40):
    for kind in ("everyone", "chain"):
        for eps in (.01, .1):
            if kind == "everyone":
                C = (1 - eps) * np.eye(n) + eps / n
            else:
                A = np.eye(n, k=1) + np.eye(n, k=-1)
                C = np.diag(1 - eps / 2 * A.sum(1)) + eps / 2 * A
            if n == 40 and kind == "chain":
                continue            # needs a start without a floor of infected people in the other cities, see chain.py
            y0 = np.full(n, 1e-30)
            y0[0] = 1e-5
            s = net(C * 3 / 7, np.full(n, 1 / 7), np.full(n, 1 / Y), y0, 12 * Y)
            I = np.exp(s.y[:n])
            first = [s.t[np.argmax(c > .1)] for c in I]
            tot = I.mean(0)
            k = np.where((tot[1:-1] > tot[:-2]) & (tot[1:-1] >= tot[2:]))[0] + 1
            off = [s.t[np.where(abs(c / I[0, -1] - 1) > .2)[0][-1]] / Y for c in I]
            print("%3d cities %-8s eps=%.2f: first wave reaches 10 %% between day %4.0f and %4.0f; total peaks %% %s; within 20 %% after %.1f (first) to %.1f (last city) years"
                  % (n, kind, eps, min(first), max(first), " ".join("%.1f" % (100 * p) for p in tot[k][:5]), min(off), max(off)))
