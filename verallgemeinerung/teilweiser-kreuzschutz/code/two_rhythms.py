"""Same parameters, two starts: steady coexistence or lasting waves (history model, protection only, "single").

Second, separately written integration (SciPy, the eight classes themselves) of a rounded example.
The far start is the steady state with the infected of strain 2 cut to a tenth (the rest moved to P).
The scan over R02 uses another far start with very deep troughs, run by arrival_order.integrate.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from history_model import equilibrium, invasion
from arrival_order import integrate, convert

a12, a21, g1, g2, w1, w2 = 0.99, 0.11, 1.0, 7.7, 1 / 60, 1 / 2500


def f(t, x, b1, b2):
    S, I1, I2, J1, J2, R1, R2, P = x
    F1, F2 = b1 * (I1 + J1), b2 * (I2 + J2)
    return [-(F1 + F2) * S + w1 * R1 + w2 * R2, F1 * S - g1 * I1, F2 * S - g2 * I2, a21 * F1 * R2 - g1 * J1,
            a12 * F2 * R1 - g2 * J2, g1 * I1 - a12 * F2 * R1 - w1 * R1 + w2 * P,
            g2 * I2 - a21 * F1 * R2 - w2 * R2 + w1 * P, g1 * J1 + g2 * J2 - (w1 + w2) * P]


def find(b1, b2):
    """Coexistence equilibrium for given transmission rates by nested bisection in the forces."""
    def eq(l1, l2):
        return equilibrium([np.array([v]) for v in (l1, l2, a12, a21, g1, g2, w1, w2, w1)], "single")
    def l2_of(l1):
        return np.exp(brentq(lambda u: eq(l1, np.exp(u))[2][0] - b2 / g2, -18, 2, xtol=1e-14))
    u = brentq(lambda v: eq(np.exp(v), l2_of(np.exp(v)))[1][0] - b1 / g1, -12, 0, xtol=1e-14)
    return np.exp(u), l2_of(np.exp(u)), eq(np.exp(u), l2_of(np.exp(u)))


def start_far():
    return np.array([.40, .1, .05, .05, .05, .15, .1, .1])  # S I1 I2 J1 J2 R1 R2 P


def independent(x0, b1, b2, T, t_eval):
    s = solve_ivp(f, (0, T), x0, args=(b1, b2), method="DOP853", rtol=1e-10, atol=1e-16, t_eval=t_eval)
    assert s.success
    return np.log(s.y[1] + s.y[3]), np.log(s.y[2] + s.y[4])


def main():
    b1 = 2.2
    for R02 in (1.9, 2.0, 2.05, 2.1):
        b2 = R02 * g2
        l1, l2, (x, _, _, J) = find(b1, b2)
        q = np.array([b1, b2, a12, a21, g1, g2, w1, w2, w1])
        lead = np.linalg.eigvals(J[0]).real.max()
        o, _, _ = integrate(convert(start_far()), q, False, 2e5, 20, 1e-9)
        print(f"R01 {b1} R02 {R02}: leading real part {lead:.3g}, far start, max/min of strain 1 and 2 at the end "
              f"{np.exp(o[-1, 2] - o[-1, 0]):.4g} {np.exp(o[-1, 3] - o[-1, 1]):.4g}")
    b2, T = 2.05 * g2, 40000
    _, _, (x, _, _, J) = find(b1, b2)
    print("example R02 = 2.05, equilibrium S I1 I2 J1 J2 R1 R2 P:", x[0])
    print("eigenvalues:", np.sort_complex(np.linalg.eigvals(J[0])))
    t = np.linspace(T - 2000, T, 4001)
    near = x[0] * np.array([1, 1.1, .9, 1, 1, 1, 1, 1])
    near[7] = 1 - near[:7].sum()
    far = x[0] * np.array([1, 1, .1, 1, .1, 1, 1, 1])
    far[7] = 1 - far[:7].sum()
    curves = [independent(near, b1, b2, T, t), independent(far, b1, b2, T, t)]
    for name, (u, v) in zip(("near", "far"), curves):
        print(f"independent solver, {name} start: strain 1 from {np.exp(u.min()):.4g} to {np.exp(u.max()):.4g}, "
              f"strain 2 from {np.exp(v.min()):.4g} to {np.exp(v.max()):.4g}")
    early = independent(far, b1, b2, 2000, np.linspace(0, 2000, 20001))[1]
    print(f"far start: lowest ln Y2 on the way {early.min():.4g} (first 2000), {curves[1][1].min():.4g} (last 2000)")
    v = curves[1][1]
    peaks = t[1:-1][(v[1:-1] > v[:-2]) & (v[1:-1] >= v[2:])]
    print("times between peaks of strain 2:", np.round(np.diff(peaks), 1))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    ink, muted, colors = "#191919", "#666666", ("#257de0", "#f47230")
    fig, axes = plt.subplots(1, 2, figsize=(9.5, 4), sharey=True, facecolor="#ffffff")
    for ax, (u, v), title in zip(axes, curves, ("Start nahe am Gleichgewicht: Ruhe", "Variante 2 anfangs auf ein Zehntel: Wellen")):
        for y, c, name in ((u, colors[0], "Variante 1"), (v, colors[1], "Variante 2")):
            ax.plot(t - t[0], 100 * np.exp(y), color=c, lw=2, label=name)
        ax.set(facecolor="#ffffff", yscale="log", xlim=(0, 2000), xlabel="Zeit in Infektionsdauern (Variante 1), später Ausschnitt")
        ax.set_title(title, loc="left", color=ink, fontsize=11)
        ax.grid(axis="y", color="#e1e0d9", lw=.8)
        ax.tick_params(colors=muted, which="both", length=0)
        ax.xaxis.label.set_color(muted)
        for side in ("top", "right", "left"):
            ax.spines[side].set_visible(False)
        ax.spines["bottom"].set_color("#c3c2b7")
    axes[0].set_ylabel("Infizierte in % (logarithmisch)", color=muted)
    axes[0].yaxis.set_major_formatter(lambda y, _: f"{y:g}".replace(".", ","))
    axes[0].legend(frameon=False, labelcolor=ink, loc="center right")
    fig.tight_layout()
    fig.savefig("../zwei-rhythmen.png", dpi=170)


if __name__ == "__main__":
    main()
