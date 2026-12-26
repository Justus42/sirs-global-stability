"""Reviewer's check for pull request 348: <J ln S> <= <J><ln S> fails when p(0+) T < 1.

True periodic orbit by repeating the excursion: pause, pulse, hold, recover, constant.
Hold/constant phases use J = l (S exactly constant), so only J is discretised (step H);
S during pause/recovery comes from S' = l, and is compared with 1 - P*J at the end.
Floating point: a hint.  Averages are taken over the last of several periods.
"""
import numpy as np

H = 1 / 1000


def run(p, P, T, S0, G, eps, Lam, L, periods=6):
    n = int(round(L / H)); N = n * periods
    J = np.zeros(N); S = np.zeros(N + 1)          # J mass per cell midpoint, S at cell ends
    pk = p((np.arange(N) + .5) * H)               # density at midpoints of lag cells
    J0 = (1 - S0) / T
    tailP = P(np.arange(N + 1) * H)               # constant past J0 before time 0
    ln = np.log
    S[0] = S0; stats = np.zeros(4); pulses = []   # <J>, <ln S>, <J ln S>, <J/S>
    phase = 'const'
    for i in range(N):
        k = i % n; per = i // n
        # recovery rate in this cell: past constant part + absolutely continuous part + pulses
        l = J0 * (tailP[i] + tailP[i + 1]) / 2 + H * np.dot(pk[:i], J[i - 1::-1] if i else J[:0])
        for ti, m in pulses:
            l += m * pk[i - ti]
        s = S[i]; w = np.zeros(4)
        if k == 0: phase = 'pause'
        if k == int(round(G / H)):
            m = s - np.exp(-Lam); pulses.append((i, m)); a = np.exp(-Lam)
            F = lambda x: x * ln(x) - x
            w += [m, 0, (F(s) - F(a)), ln(s) + Lam]; s = a; phase = 'hold'; t0 = i
        if phase == 'hold' and i - t0 >= round(eps / H): phase = 'recover'
        if phase == 'recover' and s >= S0: phase = 'const'
        if phase in ('pause', 'recover'):
            e = s + l * H
            F = lambda x: x * ln(x) - x
            w[1] += (F(e) - F(s)) / l if l > 0 else H * ln(s)
        else:
            J[i] = l; e = s; w += [l * H, H * ln(s), l * H * ln(s), l * H / s]
        S[i + 1] = e
        if per == periods - 1: stats += w
    # consistency: S = 1 - P*J recomputed from J alone at the ends of some cells
    err = 0
    for i in range(N - n, N, max(1, n // 40)):
        t = (i + 1) * H
        c = J0 * (T - np.trapezoid(P(np.linspace(0, t, 4001)), dx=t / 4000))
        c += H * np.dot(P(t - (np.arange(i + 1) + .5) * H), J[:i + 1]) + sum(m * P(np.array([t - ti * H]))[0] for ti, m in pulses if ti <= i)
        err = max(err, abs(1 - c - S[i + 1]))
    mj, ml, mjl, mjs = stats / L
    return mjl - mj * ml, ml + ln(mjs) - ln(mj), err


from scipy.stats import gamma
C = {
    'exp(-t) (control)': (lambda t: np.exp(-t), lambda t: np.exp(-t), 1.),
    'max(1-t,0)': (lambda t: 1. * (t < 1), lambda t: np.maximum(1 - t, 0), .5),
    'Gamma 2': (lambda t: t * np.exp(-t), lambda t: (1 + t) * np.exp(-t), 2.),
    'SIRS 1:1.5': (lambda t: 3 * (np.exp(-t) - np.exp(-1.5 * t)), lambda t: 3 * np.exp(-t) - 2 * np.exp(-1.5 * t), 1 + 1 / 1.5),
}
print("excess = <J ln S> - <J><ln S>, positive = intermediate inequality violated; Psi < 0 = (*) violated")
for name, (p, P, T) in C.items():
    for Lam in (5, 40, 100):
        G, eps, L = (.95, .5, 6) if name[:3] == 'max' else (3 * T if name[0] != 'e' else 3., .3 * T, 12 * T)
        if L > 6: H = 1 / 250
        else: H = 1 / 1000
        x, psi, err = run(p, P, T, .05, G, eps, Lam, L, 3)
        print("%-18s Lambda %4d  excess %+.4f  Psi %+.3f   max |S - (1-P*J)| %.1e" % (name, Lam, x, psi, err), flush=True)
