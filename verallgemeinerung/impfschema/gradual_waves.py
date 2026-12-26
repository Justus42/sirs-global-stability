"""Example with realistic durations, checked by an independent time simulation (simulate.cpp, no linearisation).
7 days infectious, R0 = 3. Gradual loss: 80 % protection right after a booster or an infection, the rest is lost at a
random clock time with mean 2 years, cv 0.45 (read as average susceptibility of everybody). Boosters every 2 years on average.
clock: the interval is counted from the last infection or booster, spread cv. calendar: dates every 2 years exactly,
not moved by infection. growth: linear growth rate per year; fit: growth of the first small peaks in the simulation.
This is a calculation in a simple model. No recommendation for real vaccination programmes.
Usage: gradual_waves.py path_to_simulate"""
import subprocess
import sys
import numpy as np
from gradual import city, at_interval, calendar_for, sigma
Y = 365.
Q, TH, CT, M, R0 = .2, 2 * Y, .45, 2 * Y, 3.


def simulate(mode, sig, v, dt, gamma, beta, y0, kick, steps):
    txt = f"{mode} {len(sig)} {steps} {dt} {gamma} {beta} {y0} {kick}\n" + " ".join(map(repr, map(float, sig)))
    if mode == "clock":
        txt += "\n" + " ".join(map(repr, map(float, v)))
    out = subprocess.run([sys.argv[1]], input=txt, capture_output=True, text=True, check=True).stdout.split()
    return np.array(out, float).reshape(-1, 3)


def fit(t, y, y0):
    """rate from the logarithm of successive maxima of |y / y0 - 1| while it is below 30 per cent"""
    d = np.abs(y / y0 - 1)
    i = np.where((d[1:-1] > d[:-2]) & (d[1:-1] >= d[2:]))[0] + 1
    big = np.where(d > .3)[0]
    end = t[big[0]] if len(big) else t[-1]
    i = i[(t[i] > 4) & (t[i] < end) & (d[i] > 1e-5)]
    return np.polyfit(t[i], np.log(d[i]), 1)[0] if len(i) > 2 else np.nan


def table():
    print(__doc__)
    dt = .5
    for cv in (.1, .2, .3, .5, 1., 0):
        c = city(Q, TH, CT, cv or .5, M if cv else 3 * M, R0=R0)
        e = at_interval(c, M if cv else np.inf)
        nz, z = c.stability(e, pad=2 ** 17)
        n = int((min(6, 1 + 9 * cv) if cv else 10) * M / dt)
        G = c.G(M) if cv else np.ones(c.n)
        g = np.interp(np.arange(n + 1) * dt, np.append(0, c.mid), np.append(1, G))
        v = np.where(g[:-1] > 1e-12, 1 - g[1:] / np.maximum(g[:-1], 1e-300), 1.)
        r = simulate("clock", sigma((np.arange(n) + .5) * dt, Q, TH / M, CT, M), v, dt, c.gamma, c.beta, e["y"], 1.02, int(300 * Y / dt))
        t, y = r[:, 0] / Y, r[:, 1]
        last = t > 200
        print("%-14s equilibrium %.4f %%, doses/yr %.4f, growing modes %d, growth %+.3f, period %.2f yr | simulation: fit %+.3f, years 200-300: min %.5f max %.3f mean %.4f %%, doses/yr %.4f" % (
            "clock cv %.1f" % cv if cv else "no boosters", 100 * e["y"], e["doses"] * Y, round(nz), z.real * Y, 2 * np.pi / z.imag / Y, fit(t, y, e["y"] if round(nz) else y[last].mean()),
            100 * y[last].min(), 100 * y[last].max(), 100 * y[last].mean(), r[last, 2].mean()), flush=True)
    F, y0, D = calendar_for(Q, TH, CT, M, R0, 1 / 7.)
    n = 730
    r = simulate("calendar", sigma((np.arange(n) + .5) * M / n, Q, TH / M, CT, M), None, M / n, 1 / 7., R0 / 7., y0, 1.3, 100 * n)
    t, y = r[:, 0] / Y, r[:, 1]
    print("calendar exact equilibrium %.4f %%, doses/yr %.4f; simulation with a kick of 30 %% at year 100:" % (100 * y0, D * Y))
    for lo, hi in ((0, 20), (80, 99.9), (100, 110), (120, 140), (180, 200)):
        s = y[(t >= lo) & (t < hi)]
        print("   years %3d-%3d: min %.5f max %.5f %%" % (lo, round(hi), 100 * s.min(), 100 * s.max()))


def figure():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    dt = .5
    fig, ax = plt.subplots(3, 1, figsize=(8, 6.6), sharex=True)
    for x, cv, name in ((ax[0], .2, "Uhr startet nach Infektion neu, Abstand 2 Jahre ± 20 %: Wellen"), (ax[1], 1., "Uhr startet nach Infektion neu, rein zufälliger Abstand, im Mittel 2 Jahre: pendelt sich ein")):
        c = city(Q, TH, CT, cv, M, R0=R0)
        e = at_interval(c, M)
        n = int(min(6, 1 + 9 * cv) * M / dt)
        g = np.interp(np.arange(n + 1) * dt, np.append(0, c.mid), np.append(1, c.G(M)))
        v = np.where(g[:-1] > 1e-12, 1 - g[1:] / np.maximum(g[:-1], 1e-300), 1.)
        r = simulate("clock", sigma((np.arange(n) + .5) * dt, Q, TH / M, CT, M), v, dt, c.gamma, c.beta, e["y"], 1.3, int(60 * Y / dt))
        x.plot(r[:, 0] / Y, 100 * r[:, 1], color="#1f5fa8", lw=1.4)
        x.set_title(name, fontsize=10, loc="left")
    F, y0, D = calendar_for(Q, TH, CT, M, R0, 1 / 7.)
    n = 730
    r = simulate("calendar", sigma((np.arange(n) + .5) * M / n, Q, TH / M, CT, M), None, M / n, 1 / 7., R0 / 7., y0, 1.3, 120 * n)
    t = r[:, 0] / Y - 120
    ax[2].plot(t[t >= 0], 100 * r[t >= 0, 1], color="#1f5fa8", lw=1.4)
    ax[2].set_title("Fester Termin alle 2 Jahre, eine Infektion verschiebt ihn nicht: pendelt sich ein", fontsize=10, loc="left")
    ax[2].set_xlabel("Jahre nach einer kleinen Störung (30 % mehr Infizierte)")
    for x in ax:
        x.set_ylabel("Infizierte in %"); x.set_ylim(0, None); x.set_xlim(0, 60); x.spines[["top", "right"]].set_visible(False); x.grid(alpha=.25)
    ax[2].set_ylim(0, .3)
    fig.text(.01, .005, "Rechenmodell, eine Stadt, R0 = 3, 7 Tage ansteckend, 80 % Schutz am Anfang. Keine Empfehlung für echte Impfprogramme.", fontsize=7.5, color="#555")
    fig.tight_layout(rect=(0, .02, 1, 1))
    fig.savefig("results/wellen.png", dpi=160)


if __name__ == "__main__":
    figure() if "figure" in sys.argv else table()
