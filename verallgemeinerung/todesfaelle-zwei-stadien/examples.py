"""Two explicit examples when infection depends on shares and people die in the first stage.
B: one city, births b N, only the second stage infects: threshold number below 1, two equilibria with infection.
C: constant immigration, one-way ring of equal cities, only the second stage infects: unstable equilibrium.
Equilibria, eigenvalues and simulations come from the equations written out here, not from shares.py."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from shares import response


def rhs_b(c, beta):
    mu, nu, dl, al, ka, ga, da, dy, b = (c[k] for k in ["mu", "nu", "dl", "al", "ka", "ga", "da", "dy", "b"])

    def f(t, u):  # shares; mu drops out, the population itself grows at rate b - mu - D
        x, a, y, z = u
        J = beta * x * y
        D = da * a + dy * y
        return [b - (b + nu - D) * x + dl * z - J, J - (al + ka + b + da - D) * a, al * a - (ga + b + dy - D) * y,
                ka * a + ga * y + nu * x - (dl + b - D) * z]

    return f


def example_b():
    c = dict(mu=0.02, nu=0.0, dl=20.0, al=0.2, ka=0.0, ga=0.05, da=20.0, dy=0.0, eta=0.0)
    b = 0.05
    beta = lambda F: F / response(c, F, "B", b)[0][2]
    F = np.exp(np.linspace(-14, 6, 4001))
    B = np.array([beta(q) for q in F])
    thr = (c["al"] + c["ka"] + b + c["da"]) * (c["ga"] + b + c["dy"]) / c["al"] * (1 + c["nu"] / (c["dl"] + b))
    print("B:", c, "b", b)
    print(f"   threshold number at the turning point {B.min() / thr:.4f} (F {F[B.argmin()]:.3g}); limit F -> 0: "
          f"{B[0] / thr:.6f}")
    R = (B.min() / thr + 1) / 2
    k = B.argmin()
    print(f"   threshold number {R:.4f}:")
    lo = brentq(lambda q: beta(q) - R * thr, F[0], F[k]) if B[0] > R * thr else None
    hi = brentq(lambda q: beta(q) - R * thr, F[k], F[-1])
    f = rhs_b({**c, "b": b}, R * thr)
    for q in (lo, hi):
        u = response(c, q, "B", b)[0]
        d = np.array(f(0, u))
        print("   equilibrium shares", np.round(u, 6), f"residual {abs(d).max():.1e}, growth rate of the "
              f"population {b - c['mu'] - c['da'] * u[1]:.4f}")
    u = response(c, lo, "B", b)[0]
    for s in (0.8, 1.2):
        v = u * [1, s, s, 1]
        v[0] += 1 - v.sum()
        q = solve_ivp(f, (0, 3000), v, method="Radau", rtol=1e-10, atol=1e-30)
        w = q.y[:, -1]
        print(f"   start at {s} times the smaller equilibrium: shares a, y at the end {w[1]:.3e} {w[2]:.3e}")


def turning(c, b, share):
    """share: part of the infections at small prevalence that comes from the second stage; returns the smallest
    threshold number with infection, and where"""
    r, rho = c["al"] + c["ka"] + b + c["da"], c["ga"] + b + c["dy"]
    F = np.exp(np.linspace(-20, 8, 3001))
    U = np.array([response(c, q, "B", b)[0] for q in F])
    R = F / ((1 - share) * U[:, 1] * r + share * U[:, 2] * r * rho / c["al"])  # vaccination 0
    k = R.argmin()
    return R[k], F[k], U[k]


def rule(c, b, share=1.0):
    """hand-derived sign for small prevalence, vaccination 0: positive means equilibria with threshold number below 1"""
    r, rho, e = c["al"] + c["ka"] + b + c["da"], c["ga"] + b + c["dy"], c["dl"] + b
    q = c["al"] / rho
    return (c["da"] + c["dy"] * q) * (1 / r + share / rho) - (1 + q + (c["ka"] + c["ga"] * q) / e)


def check_rule(m=3000):
    from model import random_city
    rng = np.random.default_rng(3)
    agree = pos = known = 0
    off = [0.0]
    for _ in range(m):
        c = random_city(rng, 4.0, vacc=0.0)
        c["da"], b, w = np.exp(rng.uniform(-4, 4)), np.exp(rng.uniform(-4, 4)), rng.random()
        s = rule(c, b, w)
        r, rho = c["al"] + c["ka"] + b + c["da"], c["ga"] + b + c["dy"]
        F = 1e-5 * min(1, b, c["dl"], rho, r)
        u = response(c, F, "B", b)[0]
        R = F / ((1 - w) * u[1] * r + w * u[2] * r * rho / c["al"])
        if abs(R - 1) > 1e-11:
            known += 1
            agree += (R < 1) == (s > 0)
            pos += s > 0
            if (R < 1) != (s > 0):
                off.append(abs(R - 1))
    print(f"rule for small prevalence: random cities {known}, sign agrees in {agree}, equilibria below threshold in {pos}; "
          f"where it disagrees, |threshold number - 1| is at most {max(off):.0e} (rounding)")


def carriers():
    """acute illness of 4 weeks, then a carrier state for life in a few per cent; rates per year. Illustration only."""
    b = 0.03
    for death, carrier in ((0.15, 0.03), (0.01, 0.03)):
        for years in (1, 10):
            for share in (1.0, 0.3):
                r = 13.0
                c = dict(mu=b, nu=0.0, dl=1 / years, al=carrier * r, ka=(1 - death - carrier) * r, ga=0.0, da=death * r,
                         dy=0.0, eta=0.0)
                R, F, u = turning(c, b, share)
                print(f"   deaths {death:.0%}, carriers {carrier:.0%}, immunity {years} y, infections from carriers "
                      f"{share:.0%}: rule {rule(c, b, share):+.1f}, smallest threshold number {R:.4f}, there carriers "
                      f"{u[2]:.1%} of all, disease deaths per year {c['da'] * u[1]:.2%} of all")


def example_c(n=60, quiet=False):
    c = dict(mu=0.05, nu=0.0, dl=30.0, al=0.02, ka=0.0, ga=9.0, da=30.0, dy=0.0, eta=0.0)
    c.update(BEST)
    F, L = c.pop("F"), 1.0
    mu, nu, dl, al, ka, ga, da, dy = (c[k] for k in ["mu", "nu", "dl", "al", "ka", "ga", "da", "dy"])
    u, _, h = response(c, F, "C")
    beta = F / u[2]
    r, rho, e = al + ka + mu + da, ga + mu + dy, dl + mu

    def f(t, q):
        x, a, y, z = q.reshape(4, n)
        s = y / (x + a + y + z)
        J = beta * x * np.roll(s, 1)
        return np.concatenate([L - (mu + nu) * x + dl * z - J, J - r * a, al * a - rho * y, ka * a + ga * y + nu * x - e * z])

    A = np.array([[-mu - nu - F, 0, 0, dl], [F, -r, 0, 0], [0, al, -rho, 0], [nu, ka, ga, -e]])
    E = np.linalg.solve(A, [-L, 0, 0, 0])
    q0 = np.repeat(E, n)
    J = np.empty((4 * n, 4 * n))
    for k in range(4 * n):
        d = np.zeros(4 * n)
        d[k] = 1e-6 * q0[k]
        J[:, k] = (f(0, q0 + d) - f(0, q0 - d)) / (2 * d[k])
    v = np.linalg.eigvals(J)
    k = v.real.argmax()
    if quiet:
        return v[k].real
    R0 = beta * al / (r * rho) / (1 + nu / e)
    print("C:", c, f"F {F}, ring of {n}, beta {beta:.6g}, threshold number {R0:.4g}")
    print(f"   largest response {h.max():.5f}; residual {abs(f(0, q0)).max():.1e}; eigenvalue with largest real part "
          f"{v[k].real:.5f} +- {abs(v[k].imag):.4f} i, positive {(v.real > 1e-9).sum()}")
    if v[k].real > 0:
        s = q0 * (1 + 1e-3 * np.random.default_rng(1).standard_normal(4 * n))
        T = 40 / v[k].real
        q = solve_ivp(f, (0, T), s, method="LSODA", rtol=1e-8, atol=1e-12, t_eval=np.linspace(0, T, 4001))
        Y = q.y[2 * n] / E[2]
        for i in range(5):
            w = Y[800 * i:800 * i + 800]
            print(f"   time {T * i / 5:.0f} to {T * (i + 1) / 5:.0f}: y in city 1 / equilibrium from {w.min():.4f} to {w.max():.4f}")


BEST = dict(mu=0.05, dl=30.0, al=0.02, ka=0.1, ga=9.0, da=30.0, dy=0.5, F=2.5)

if __name__ == "__main__":
    example_b()
    check_rule()
    print("carriers after an acute illness:")
    carriers()
    example_c()
    for n in range(4, 40):  # smallest ring with an unstable equilibrium
        if example_c(n, quiet=True) > 1e-9:
            print("   smallest unstable ring of this kind:", n)
            break
