"""Floating point only: a simulation, no proof.

1. Positive control: Tudor's own measles setting (pp. 144-145). The model must
   reproduce his susceptible levels and his yearly incidence.
2. Where do solutions of the three-group example go? Several starts, long runs.

Usage: python3 simulate.py [figure.png]
"""
import sys

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

from rigorous import example, positive_example
from tudor_model import Tudor


def floats(m):
    f = lambda v: [float(x) for x in v]
    return Tudor(f(m.N), f(m.rho), f(m.mu), f(m.gam), [f(r) for r in m.lam], f(m.theta), f(m.eps), float(m.phi))


def run(m, x0, T, t_eval=None):
    """Integrate S and log I, so small I stays accurate."""
    n = m.n

    def f(t, z):
        I = np.exp(z[n:])
        d = np.array(m.rhs(list(z[:n]) + list(I)))
        return np.concatenate([d[:n], d[n:] / I])
    z0 = np.concatenate([x0[:n], np.log(x0[n:])])
    s = solve_ivp(f, (0, T), z0, method="LSODA", rtol=1e-10, atol=1e-12, t_eval=t_eval)
    assert s.success, s.message
    return s.t, np.vstack([s.y[:n], np.exp(s.y[n:])])


def measles(theta):
    N = [16023650.0, 33967500.0, 162961884.0]
    D = [59585.0, 13479.0, 1819815.0]
    mu = [d / (365 * k) for d, k in zip(D, N)]
    rho1 = sum(D) / (365 * N[0]) - mu[0]
    rho2 = rho1 * N[0] / N[1] - mu[1]
    mu3 = rho2 * N[1] / N[2]
    a = [0.4, 1.12, 0.28]
    tot = sum(x * k for x, k in zip(a, N))
    lam = [[a[i] * N[i] / tot * a[j] for j in range(3)] for i in range(3)]
    m = Tudor(N, [rho1, rho2, 0.0], [mu[0], mu[1], mu3], [0.125] * 3, lam, theta)
    t, y = run(m, [0.7, 0.2, 0.05, 1e-4, 1e-4, 1e-5], 365 * 600)
    x = fsolve(m.rhs, y[:, -1], xtol=1e-13)
    inc = sum(i * k for i, k in zip(x[3:], N)) * 365 / 8
    ev = np.linalg.eigvals(np.array(m.jacobian(list(x)), float))
    return x, inc, ev.real.max(), max(map(abs, m.rhs(list(x))))


def main():
    print("Positive control, Tudor's measles parameters")
    print("  paper: S = 0.7, 0.2, 0.05; incidence 1,755,000 without and 183,580 with theta = 2.1e-4")
    for th in ([0.0] * 3, [2.1e-4] * 3):
        x, inc, re, res = measles(th)
        print(f"  theta={th[0]:.1e}: S = {np.round(x[:3], 3)}, incidence {inc:,.0f} per year, "
              f"max Re eigenvalue {re:.2e} per day, residual {res:.0e}")

    curves = []
    for name, (mq, xq), T in (("example", example(), 250.0), ("all parameters positive", positive_example(), 250.0),
                              ("control gamma=40", example(gam=40), 60.0)):
        m, eq = floats(mq), np.array([float(v) for v in xq])
        print(f"\n{name}: equilibrium I_3 = {eq[5]:.6f}")
        starts = {
            "equilibrium, I shifted by 0.1 %": np.concatenate([eq[:3], eq[3:] * 1.001]),
            "almost disease-free, I = 1e-9": np.array([1 - 2e-9] * 3 + [1e-9] * 3) * 1.0,
            "S = 0.5, I = 0.2": np.array([0.5] * 3 + [0.2] * 3),
            "mostly immune, S = I = 0.01": np.array([0.01] * 6),
            "only group 1 infected": np.array([0.5, 0.1, 0.02, 1e-3, 1e-12, 1e-12]),
        }
        for label, x0 in starts.items():
            te = np.linspace(0, T, int(T * 2000) + 1)
            t, y = run(m, x0, T, te)
            assert (y > 0).all() and (y[:3] + y[3:] < 1 + 1e-9).all()
            w = t > T - 10
            I3, tt = y[5][w], t[w]
            pk = np.where((I3[1:-1] > I3[:-2]) & (I3[1:-1] >= I3[2:]))[0] + 1
            amp = I3.max() - I3.min()
            if amp < 1e-6 * eq[5]:
                txt = "constant" + (", at the equilibrium" if np.allclose(y[:, -1], eq, rtol=1e-5) else ", ELSEWHERE")
            else:
                per = np.diff(tt[pk])
                txt = f"period {per.mean():.5f} (spread {np.ptp(per):.1e})"
            print(f"  {label:34s} last 10 units: I_3 in [{I3.min():.6f}, {I3.max():.6f}], {txt}")
            if name == "example":
                curves.append((label, t, y[5], eq[5]))
    if len(sys.argv) > 1:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig, ax = plt.subplots(1, 2, figsize=(11, 3.8), sharey=True, layout="constrained")
        for k, c in ((0, "#1f77b4"), (2, "#d95f02")):
            label, t, I3, e = curves[k]
            lab = {0: "Start 0,1 % neben dem Gleichgewicht", 2: "Start mit S = 0,5 und I = 0,2"}[k]
            w = t <= 40
            ax[0].plot(t[w], 100 * I3[w], color=c, lw=0.8, label=lab, zorder=3 - k)
            w = t >= t[-1] - 1.5
            ax[1].plot(t[w], 100 * I3[w], color=c, lw=1.8, label=lab)
        for a in ax:
            a.axhline(100 * e, color="black", ls="--", lw=1, label="Gleichgewicht")
            a.set_xlabel("Zeit (Einheit: mittlere Lebensdauer)")
        ax[0].set_ylim(0, 100 * curves[0][2][-3000:].max() * 1.5)
        ax[0].set_title("Anfang")
        ax[1].set_title("Ende des Laufs: beide schwingen weiter")
        ax[0].set_ylabel("Infizierte in Gruppe 3 (%)")
        ax[0].legend(loc="upper right", fontsize=8)
        fig.savefig(sys.argv[1], dpi=160)


if __name__ == "__main__":
    main()
