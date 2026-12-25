"""Floating-point simulation of the time-dependent age model (illustration, no proof).

Every cohort is stepped along its characteristic with the pressure frozen during one step.
In each age stage only one transition is active, so a step is an exact exponential.
Writes results/simulate.txt and results/niveaus.png.
"""
from multiprocessing import Pool
import numpy as np

A = np.array([0, 20, 21, 22, 23, 24, 44, 70])  # stage boundaries in years
C0, C, K = 1 / 40, 4.0, 400.0
LOW, MID, HIGH = 0.028820799308, 0.321907429068, 3.825448964219


class Model:
    def __init__(self, n=20):
        self.n, self.h = n, 1 / n
        age = (np.arange(A[-1] * n) + 0.5) / n
        st = np.searchsorted(A, age, side="right")  # stage 1..7
        self.age, self.st = age, st
        self.b = np.select([st == 1, st == 3, st == 6], [1 / 20, K, 1 / 20], 0.0)
        self.g = np.where((st == 2) | (st == 5), 8.0, 0.0)
        self.w = np.where(st == 4, 8.0, 0.0)
        self.H = np.select([st == 4, st == 7], [C0, C / 26], 0.0)

    def step(self, X, J):
        s, i, r = X
        a, b, c = -np.expm1(-self.b * J * self.h), -np.expm1(-self.g * self.h), -np.expm1(-self.w * self.h)
        Y = np.array([s * (1 - a) + r * c, i * (1 - b) + s * a, r * (1 - c) + i * b])
        Z = np.empty_like(Y)
        Z[:, 1:] = Y[:, :-1]
        Z[:, 0] = (1, 0, 0)
        return Z

    def equilibrium(self, J):
        X = np.zeros((3, len(self.age)))
        X[0] = 1
        for _ in range(len(self.age) + 1):
            X = self.step(X, J)
        return X

    def V(self, X):
        return float(self.H @ X[1]) * self.h

    def run(self, X, T, factor=lambda t, V: 1.0):
        out = []
        for m in range(int(round(T * self.n))):
            t, V = m * self.h, self.V(X)
            J = factor(t, V) * V
            out.append((t, J, X[1].mean()))
            X = self.step(X, J)
        return X, np.array(out)


def final(m, X, T, f=lambda t, V: 1.0):
    _, o = m.run(X, T, f)
    return o


def table_entry(arg):
    red, D = arg
    m = Model()
    return final(m, m.equilibrium(HIGH), D + 500, lambda t, V: 1 - red if t < D else 1.0)[-1, 1]


def main():
    m = Model()
    eq = {k: m.equilibrium(J) for k, J in (("low", LOW), ("mid", MID), ("high", HIGH))}
    print("infected share of all ages (uniform age distribution 0-70):")
    for k, X in eq.items():
        print(f"  {k:4s} {X[1].mean():.4f}   V = {m.V(X):.5f}")
    print("\nstarts (pressure after 600 years):")
    rng = np.random.default_rng(1)
    for seed in (1e-6, 1e-4, 1e-3, 1e-2, 0.1, 0.5, 1.0):
        X = np.zeros((3, len(m.age)))
        X[1] = seed
        X[0] = 1 - seed
        o = final(m, X, 600)
        print(f"  everyone susceptible except share {seed:g} infected: {o[-1,1]:.5f}")
    cnt = {}
    for _ in range(40):
        q = rng.dirichlet([0.5, 0.5, 0.5], size=7)[m.st - 1].T
        J = final(m, q, 600)[-1, 1]
        key = "high" if abs(J - HIGH) < 1e-3 else "low" if abs(J - LOW) < 1e-3 else "other"
        cnt[key] = cnt.get(key, 0) + 1
    print("  40 random starts (one mixture per age stage):", cnt)
    for f in (0.99, 1.01):
        o = final(m, m.equilibrium(MID * f), 900)
        print(f"  start at profile of {f} * middle pressure: {o[-1,1]:.5f}")
    print("\nreduction by a fixed share for D years, start on the high level; pressure 500 years later")
    Ds = (20, 30, 40, 50, 60, 80, 100, 120, 150, 200, 300)
    print("  share " + "".join(f"{D:>8d}" for D in Ds))
    reds = (0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95)
    with Pool(4) as pool:
        values = iter(pool.map(table_entry, [(red, D) for red in reds for D in Ds], chunksize=2))
    for red in reds:
        row = [next(values) for _ in Ds]
        print(f"  {red:5.2f} " + "".join(f"{x:8.3f}" for x in row))
    cap = lambda t, V: min(1.0, 0.05 / V)
    o = final(m, eq["high"], 500, cap)
    raw = o[:, 1] >= 0.05 - 1e-12
    print(f"\ncap at 1/20: binding until year {o[raw,0].max():.1f}, final pressure {o[-1,1]:.5f}")
    plot(m, eq)


def plot(m, eq):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), layout="constrained")
    for red, D, col in ((0.7, 120, "#1f6fb4"), (0.7, 50, "#d1762b")):
        o = final(m, eq["high"], 300, lambda t, V: 1 - red if t < D else 1.0)
        ax[0].plot(o[:, 0], o[:, 1], color=col, label=f"{int(red*100)} % weniger Übertragung für {D} Jahre")
        ax[0].plot([0, D], [1.6e-2 if D == 120 else 1.3e-2] * 2, color=col, lw=5, solid_capstyle="butt")
    for J, txt in ((HIGH, "oberes Niveau"), (LOW, "unteres Niveau")):
        ax[0].axhline(J, color="0.6", lw=0.8, ls=":")
        up = J > 1
        ax[0].text(300, J * (1.08 if up else 0.92), txt, ha="right", va="bottom" if up else "top", fontsize=9, color="0.3")
    ax[0].set(yscale="log", xlabel="Jahre seit Beginn der Maßnahme", ylabel="Ansteckungsdruck J", ylim=(1e-2, 8))
    ax[0].set_title("Künstliches Beispiel: befristete Maßnahme (Balken: Dauer)", fontsize=11)
    ax[0].legend(frameon=False, fontsize=9, loc="center right", bbox_to_anchor=(1, 0.55))
    for k, col, lab in (("high", "#d1762b", "oberes Niveau"), ("low", "#1f6fb4", "unteres Niveau")):
        ax[1].plot(m.age, 100 * eq[k][1], color=col, label=lab)
    ax[1].set(xlabel="Alter (Jahre)", ylabel="Infizierte in diesem Alter (%)", ylim=(0, 104), xlim=(0, 70))
    ax[1].set_title("Künstliches Beispiel: dieselben Raten, zwei Niveaus", fontsize=11)
    ax[1].legend(frameon=False, fontsize=9, loc="center", bbox_to_anchor=(0.62, 0.45))
    for x in ax:
        x.spines[["top", "right"]].set_visible(False)
    fig.savefig("results/niveaus.png", dpi=160)


if __name__ == "__main__":
    main()
