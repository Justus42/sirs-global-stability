"""Time runs for example 1 of two_cities_certificate.py (float), and the figure in BERICHT.md."""
import sys
import numpy as np

OM, A1, G, CO, CX, DA = 75.0, 40.0, 6.0, 0.23, 4.8, 0.025
SYM, PAIR = 0.0750, (0.175, 0.0359)      # equilibria, rounded (two_cities_certificate.py)
N = round(OM / DA)
age = (np.arange(N) + 0.5) * DA
old = age > A1


def steady(J):
    s = np.exp(-J * age)
    return s, J * (s - np.exp(-G * age)) / (G - J)


def run(J0, years, cut=None):
    """J0: pressures that produced the starting profiles.  cut = (city, from, to, factor) scales its contacts."""
    s, i = (np.stack(z) for z in zip(*(steady(J) for J in J0)))
    out, eg, last = [], np.exp(-G * DA), None
    for t in range(round(years / DA)):
        lam = CO * DA * i.sum(1) + CX * DA * i[::-1, old].sum(1)
        if cut and cut[1] <= t * DA < cut[2]:
            lam[cut[0]] *= cut[3]
        if t % round(1 / DA) == 0:
            out.append(lam.copy())
        mid = lam if last is None else np.maximum(1.5 * lam - 0.5 * last, 0)    # second order in time
        last = lam
        new = s * -np.expm1(-mid * DA)[:, None]
        s = s - new
        i = (i + new / 2) * eg + new / 2
        s[:, 1:], i[:, 1:] = s[:, :-1].copy(), i[:, :-1].copy()
        s[:, 0], i[:, 0] = 1.0, 0.0
    return np.array(out)


if __name__ == "__main__":
    J = SYM
    a = run((J * 1.05, J * 0.95), 400)
    b = run((J * 0.6, J * 1.5), 400)
    c = run(PAIR, 400, cut=(0, 50, 80, 0.3))
    for name, o in (("A slightly higher at the start", a), ("B higher at the start", b),
                    ("start in (high, low), contacts of A cut to 30 % in years 50-80", c)):
        print(f"{name}: year 0 {o[0].round(4)}, 100 {o[100].round(4)}, 200 {o[200].round(4)}, 399 {o[-1].round(4)}")
    if len(sys.argv) > 1:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig, ax = plt.subplots(1, 2, figsize=(10, 4), sharey=True)
        for k, (o, ti) in enumerate(((a, "Stadt A startet etwas höher"), (b, "Stadt B startet höher"))):
            for c_, (col, lab) in enumerate((("#2a78d6", "Stadt A"), ("#eb6834", "Stadt B"))):
                ax[k].plot(np.arange(len(o)), 100 * o[:, c_], color=col, lw=2)
                ax[k].text(len(o) + 4, 100 * o[-1, c_], lab, color="#333333", va="center")
            ax[k].set_title(ti, fontsize=11, loc="left")
            ax[k].set_xlabel("Jahre")
            ax[k].set_xlim(0, 470)
            ax[k].set_ylim(0, 30)
            ax[k].grid(axis="y", color="#e5e5e5", lw=0.8)
            ax[k].spines[["top", "right"]].set_visible(False)
        ax[0].set_ylabel("Ansteckungsrisiko pro Jahr\nfür Empfängliche (Rate in %)")
        fig.tight_layout()
        fig.savefig(sys.argv[1], dpi=160)
