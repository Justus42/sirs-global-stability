"""Two different waning rates, both with an annually periodic beta, for data covering a bit more than one year.

On the overlap (phases 0..eta, seen in year 0 and in year 1) the two states and h = S2/S1 obey a closed
five-dimensional ODE.  On eta..1 a smooth beta > 0 is chosen so that everything fits together at t = 1.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

g, d1, d2 = 365 / 7, 1.0, 2.0
eta = 0.10


def beta_overlap(u):
    s0, i0, s1, i1, h = u
    return (d1 * h - d2) / (h - 1) * ((1 - i0) / s0 - (1 - i1) / s1) / (i0 - i1)


def f_overlap(t, u):
    s0, i0, s1, i1, h = u
    b = beta_overlap(u)
    dh = (h - 1) * b * i0 - (d2 - d1) * h - (d1 * h - d2) * (1 - i0) / s0
    return [-b * s0 * i0 + d1 * (1 - s0 - i0), (b * s0 - g) * i0,
            -b * s1 * i1 + d1 * (1 - s1 - i1), (b * s1 - g) * i1, dh]


def run(u0):
    return solve_ivp(f_overlap, (0, eta), u0, method="LSODA", rtol=1e-11, atol=1e-13, dense_output=True)


def bump(x, c, w):
    return np.exp(-((x - c) / w) ** 2)


def beta_mid(t, q, b0, b1, db0, db1):
    """Beta on [eta, 1]: matches value and slope at both ends (log scale), three free coefficients."""
    x = (t - eta) / (1 - eta)
    L = 1 - eta
    y0, y1, m0, m1 = np.log(b0), np.log(b1), db0 / b0 * L, db1 / b1 * L
    herm = (2*x**3-3*x**2+1)*y0 + (x**3-2*x**2+x)*m0 + (-2*x**3+3*x**2)*y1 + (x**3-x**2)*m1
    w = (x * (1 - x)) ** 2 * 16
    return np.exp(herm + w * (q[0] + q[1] * np.cos(np.pi * x) + q[2] * np.cos(2 * np.pi * x) + q[3] * np.cos(3 * np.pi * x)))


def main():
    rng = np.random.default_rng(1)
    best = None
    for trial in range(4000):
        i0, i1 = 10 ** rng.uniform(-3, -1.3, 2)
        s0, s1 = rng.uniform(0.3, 0.7, 2)
        h = rng.uniform(1.02, 1.6)
        u0 = [s0, i0, s1, i1, h]
        b = beta_overlap(u0)
        if not (60 < b < 180) or h * max(s0 + 0, s1) > 0.9:
            continue
        r = run(u0)
        if not r.success or r.t[-1] < eta:
            continue
        bs = np.array([beta_overlap(x) for x in r.y.T])
        ok = (bs > 40).all() and (bs < 250).all() and (r.y[4] > 1).all() and (r.y[1] > 1e-4).all() and (r.y[3] > 1e-4).all() \
            and (r.y[4] * r.y[0] + r.y[1] < 1).all() and (r.y[4] * r.y[2] + r.y[3] < 1).all()
        if not ok:
            continue
        ue = r.y[:, -1]
        e = 1e-5
        b0, b1 = beta_overlap(ue), beta_overlap(u0)
        db0 = (b0 - beta_overlap(r.sol(eta - e))) / e
        db1 = (beta_overlap(r.sol(e)) - b1) / e

        def mid(q, dense=False):
            def f(t, v):
                bt = beta_mid(t, q, b0, b1, db0, db1)
                inc = bt * v[0] * np.exp(v[1])
                return [-inc + d1 * (1 - v[0] - np.exp(v[1])), bt * v[0] - g, -inc + d2 * (1 - v[2] - np.exp(v[1]))]
            return solve_ivp(f, (eta, 1), [ue[0], np.log(ue[1]), ue[4] * ue[0]], method="LSODA", rtol=1e-10, atol=1e-12, dense_output=dense)

        def res(q):
            m = mid(q)
            v = m.y[:, -1]
            return [v[0] - s1, 0.1 * (v[1] - np.log(i1)), v[2] - h * s1, *(1e-6 * q)]
        for start in (np.zeros(4), rng.normal(0, .5, 4)):
            try:
                sol = least_squares(res, start, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=80)
            except Exception:
                continue
            err = np.abs(sol.fun[:3]).max()
            if err < 1e-5:
                m = mid(sol.x, True)
                tt = np.linspace(eta, 1, 400)
                bb = beta_mid(tt, sol.x, b0, b1, db0, db1)
                v = m.sol(tt)
                if bb.max() / bb.min() < 6 and (v[2] + np.exp(v[1]) < 1).all() and np.exp(v[1]).min() > 1e-5:
                    sc = bb.max() / bb.min()
                    if best is None or sc < best[0]:
                        best = (sc, u0, sol.x, (b0, b1, db0, db1), err)
                        print("found", trial, "beta max/min %.2f" % sc, "closing error %.1e" % err, flush=True)
        if best and best[0] < 2.5:
            break
    if best is None:
        print("nothing found"); return
    sc, u0, q, ends, err = best
    r = run(u0)

    def b_periodic(t):
        x = t % 1.0
        return beta_overlap(r.sol(x)) if x <= eta else beta_mid(x, q, *ends)
    # h on the whole year from the two solutions, then an independent forward check with beta2 = beta1/h
    T = 1 + eta
    grid = np.linspace(0, T, 1101)

    def f1(t, v):
        inc = b_periodic(t) * v[0] * np.exp(v[1])
        return [-inc + d1 * (1 - v[0] - np.exp(v[1])), b_periodic(t) * v[0] - g, -inc + d2 * (1 - v[2] - np.exp(v[1]))]
    a = solve_ivp(f1, (0, T), [u0[0], np.log(u0[1]), u0[4] * u0[0]], method="LSODA", rtol=1e-11, atol=1e-13, t_eval=grid, max_step=.002)
    S1, I1, S2 = a.y[0], np.exp(a.y[1]), a.y[2]
    B1 = np.array([b_periodic(t) for t in grid])
    B2 = B1 * S1 / S2
    n = 1000
    print("true immunity 1 y, twin 0.5 y; data length %.2f y" % T)
    print("start: S=%.6f I=%.6f, twin S=%.6f" % (u0[0], u0[1], u0[4] * u0[0]))
    print("state after one year: S=%.6f I=%.6f (so the epidemic does not repeat annually)" % (S1[n], I1[n]))
    print("min S1 %.3f, min S2 %.3f, max S2+I %.3f, I range %.1e..%.1e" % (S1.min(), S2.min(), (S2 + I1).max(), I1.min(), I1.max()))
    print("beta1 range %.1f..%.1f, beta2 range %.1f..%.1f (1/y)" % (B1.min(), B1.max(), B2.min(), B2.max()))
    print("incidence identical by construction; periodicity error on the overlap: beta1 %.1e, beta2 %.1e (relative)" %
          (np.abs(B1[n:] / B1[:101] - 1).max(), np.abs(B2[n:] / B2[:101] - 1).max()))
    np.savez("results/twin.npz", t=grid, S1=S1, S2=S2, I=I1, B1=B1, B2=B2)


if __name__ == "__main__":
    main()
