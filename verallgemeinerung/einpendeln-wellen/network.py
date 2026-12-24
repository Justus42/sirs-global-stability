"""Coupled cities: the bound for reciprocal contacts, what coupling does to tempo and waves, uneven vaccination."""
import numpy as np
from scipy.integrate import solve_ivp
from model import spectrum, equilibrium
Y = 365.25
rng = np.random.default_rng(2)


def reciprocal(n, spread):
    """W = diag(p) C diag(q), C symmetric: contacts are mutual, susceptibility p and infectivity q free."""
    ln = lambda *s: np.exp(rng.normal(0, spread, s))
    C = ln(n, n) * (rng.random((n, n)) < rng.choice([.3, 1]))
    C = C + C.T + np.diag(ln(n)) * rng.choice([0, 1, 30])
    for i in range(n - 1):
        C[i, i + 1] = C[i + 1, i] = max(C[i, i + 1], .01)
    return ln(n)[:, None] * C * ln(n)


def draw(kind, spread, scale):
    n = rng.integers(2, 8)
    W = reciprocal(n, spread) if kind == "reciprocal" else np.exp(rng.normal(0, 2 * spread, (n, n))) * (rng.random((n, n)) < .5) + 5 * np.roll(np.eye(n), 1, 1)
    ga = np.exp(rng.normal(0, spread / 2, n))
    de = scale * np.exp(rng.normal(0, spread / 2, n))
    nu = rng.choice([0, 1]) * rng.uniform(0, 1, n) * np.minimum(ga, 3 * de)
    b = 1 + nu / de
    R = np.abs(np.linalg.eigvals(W / ga / b[:, None])).max()
    return W * (1 + np.exp(rng.normal(0, 1.2))) / R, ga, de, nu


def bounds():
    print("== bound: every swinging mode decays at least at rate (min f + min(de+nu))/2 if contacts are mutual and nu <= ga")
    for kind in ("reciprocal", "one-way parts"):
        for scale in (.3, .02):
            n = bad = badall = badcity = 0
            low = lowall = 9.
            for _ in range(10000):
                P = draw(kind, rng.choice([.3, 1.]), scale)
                r = spectrum(*P)
                if r is None:
                    continue
                (f, x, y, z), e = r
                _, ga, de, nu = P
                B = (f.min() + (de + nu).min()) / 2
                o = e[np.abs(e.imag) > 1e-7 * np.abs(e)]
                n += 1
                allb = min(B, (de + nu).min())
                if len(o):
                    q = -o.real.max() / B
                    low, bad = min(low, q), bad + (q < 1 - 1e-7)
                    badcity += -o.real.max() < (f + de + nu).min() / 2 * (1 - 1e-7)
                if (4 * f * (ga + de) > (f + de + nu) ** 2).all():
                    q = -e.real.max() / allb
                    lowall, badall = min(lowall, q), badall + (q < 1 - 1e-7)
            print("%-14s de~%.2f: %d nets, violations %d (smallest ratio %.4f); all modes against min(B, min(de+nu)), every city swinging alone: %d (%.4f); slower than the slowest city alone at the same f: %d"
                  % (kind, scale, n, bad, low, badall, lowall, badcity))

    print("\n== ring of 80 equal cities, each infected only by the next (one-way) or by both neighbours (mutual); ga=1, de=.01, R0=1.05")
    m = 80
    for nm, W in (("one-way", np.roll(np.eye(m), 1, 1)), ("mutual", (np.roll(np.eye(m), 1, 1) + np.roll(np.eye(m), -1, 1)) / 2)):
        o = np.ones(m)
        (f, *_), e = spectrum(1.05 * W, o, .01 * o, 0 * o)
        print("%-8s rate / rate of one city = %.3f" % (nm, -e.real.max() / ((f[0] + .01) / 2)))


def region(eps, R0, days, imm, spread=0., n=10, seed=3):
    """n cities, log-normal sizes; share eps of contacts goes to a randomly met person of the region (mutual contacts).
    spread: log-sd of each city's contact level and of its immunity duration."""
    g = np.random.default_rng(seed)
    N = np.exp(g.normal(0, 1, n))
    N /= N.sum()
    k = np.exp(g.normal(0, spread, n))
    k /= (k * N).sum()
    a = k * N
    C = (1 - eps) * np.diag(a) + eps * np.outer(a, a) / a.sum()
    W = C / N[:, None]
    ga, de = np.full(n, 1 / days), np.exp(g.normal(0, spread, n)) / imm
    return W * R0 / days / np.abs(np.linalg.eigvals(W)).max(), ga, de, N


def run(W, ga, de, nu, N, T, i0=1e-6, seed=None):
    """First cases in one city, the largest unless seed is given.  Day one is linear growth from there (power series, all terms
    positive), so that every city starts log variables with the infection it really received and not with an artificial floor."""
    n = len(N)
    s = int(np.argmax(N)) if seed is None else seed

    def rhs(t, u):
        y, z = np.exp(u[:n]), u[n:]
        x = 1 - y - z
        return np.concatenate([x * (W @ y) / y - ga, ga * y + nu * x - de * z])
    y0 = np.zeros(n)
    y0[s] = i0 / N[s]
    c = ga.max()
    y, term = y0.copy(), y0
    for k in range(1, 2 * n + 40):
        term = (W @ term + (c - ga) * term) / k
        y = y + term
    y = y * np.exp(-c)
    return solve_ivp(rhs, (0, T), np.concatenate([np.log(y), np.zeros(n)]), "LSODA", rtol=1e-8, atol=1e-10, t_eval=np.arange(0, T, .7))


def describe(W, ga, de, nu, N, T):
    (f, x, y, z), e = spectrum(W, ga, de, nu)
    sol = run(W, ga, de, nu, N, T)
    I = np.exp(sol.y[:len(N)])
    tot, Is = N @ I, N @ y
    k = np.where((tot[1:-1] > tot[:-2]) & (tot[1:-1] >= tot[2:]))[0] + 1
    every = tot[k]
    k = k[tot[k] > 1.2 * Is]
    kc = [np.where((c[1:-1] > c[:-2]) & (c[1:-1] >= c[2:]) & (c[1:-1] > 1.2 * s))[0].size for c, s in zip(I, y)]
    late = lambda v, s: sol.t[np.where(np.abs(v / s - 1) > .2)[0][-1]] / Y
    first = [sol.t[np.argmax(c > .5 * c[sol.t < 1.5 * Y].max())] for c in I]
    up = (np.diff(every) > 1e-4 * every[:-1]).sum()      # all peaks, not only those above 1.2 x equilibrium
    return dict(half=np.log(2) / -e.real.max(), alone=np.log(2) * 2 / (f + de + nu), n=len(k), nc=max(kc), T=late(tot, Is), Tc=max(late(c, s) for c, s in zip(I, y)),
                p=100 * tot[k][:4], Is=100 * Is, lag=max(first) - min(first), up=up)


def main():
    SC = [("mittel", 3., 7., Y, 0.), ("mittel, ungleich", 3., 7., Y, .3), ("Covid-artig", 8.2, 7., .75 * Y, 0.), ("Covid-artig, ungleich", 8.2, 7., .75 * Y, .3)]
    print("\n== ten cities, one seeded; eps = share of contacts outside. half = days to halve small swings, [lo-hi] = the cities alone at the same f")
    print("lag = days between first and last city's first wave; n = peaks of the total above 1.2x equilibrium (first included), nc = most in one city; T = years until within 20 % (total / worst city)")
    for name, R0, d, im, sp in SC:
        for eps in (1e-6, 1e-4, 1e-2, .1, 1.):
            W, ga, de, N = region(eps, R0, d, im, sp)
            r = describe(W, ga, de, np.zeros(10), N, 25 * Y)
            print("%-22s eps=%.0e half %4.0f [%.0f-%.0f]  lag %4.0f  n %d nc %d  T %.1f / %.1f  equil %.2f  peaks %s%s" % (name, eps, r["half"], r["alone"].min(), r["alone"].max(),
                  r["lag"], r["n"], r["nc"], r["T"], r["Tc"], r["Is"], " ".join("%.2f" % p for p in r["p"]), "  LATER PEAK OF THE TOTAL HIGHER" if r["up"] else ""))

    print("\n== uneven vaccination, eps = .01 and .1, equal cities: same number of doses per year at the equilibrium, spread over all or over half of the people")
    for name, R0, d, im, sp in (SC[0], SC[2]):
        for eps in (1e-2, .1):
            W, ga, de, N = region(eps, R0, d, im, sp)
            N = np.full(10, .1)
            a = N
            W = ((1 - eps) * np.eye(10) + eps / 10) * R0 / d
            doses = lambda nu: (lambda q: np.inf if q is None else N @ (nu * q[1]) * Y * 100)(equilibrium(W, ga, de, nu))
            nu0 = .4 * (R0 - 1) / im
            D = doses(np.full(10, nu0))
            half = np.r_[np.ones(5), np.zeros(5)]
            lo, hi = 0, 50 * nu0
            for _ in range(60):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if doses(mid * half) < D else (lo, mid)
            for nm, nu in (("none", 0 * half), ("all", np.full(10, nu0)), ("half", lo * half)):
                r = describe(W, ga, de, nu, N, 25 * Y)
                print("%-12s eps=%.2f %-5s doses %3.0f  half %4.0f  n %d nc %d  T %.1f / %.1f  equil %.3f  peaks %s" % (name, eps, nm, doses(nu), r["half"], r["n"], r["nc"], r["T"], r["Tc"], r["Is"],
                      " ".join("%.2f" % p for p in r["p"])))


if __name__ == "__main__":
    bounds()
    main()
