"""Weekly incidence known without error, but log beta = annual curve + small random deviation (sd s).

Maximum likelihood (independent weekly deviations): least squares of log beta_d around its week-of-year mean,
over waning d, initial immunity and, optionally, c = assumed / true infections.
Data: 10 years, true immunity 1 year (exponential) or Erlang, exact weekly model of kernel.py with I = one week.
"""
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.signal import lfilter

W = 52


def simulate(rng, s, rho, start, years, stages=1, mean=1.0, R0=2.0, a=0.1):
    burn = 30 if start == "endemic" else 0
    n = (years + burn) * W
    e = np.empty(n)
    e[0] = rng.normal()
    z = rng.normal(size=n)
    for k in range(1, n):
        e[k] = rho * e[k - 1] + np.sqrt(1 - rho ** 2) * z[k]
    b = R0 * (1 + a * np.cos(2 * np.pi * np.arange(n) / W)) * np.exp(s * e)
    q = stages / (mean * W)
    comp = np.zeros(stages)
    x = np.empty(n + 1)
    x[0] = 0.01 if burn else 1e-3
    if burn:
        comp[:] = 0.4 / stages
    for k in range(n):
        comp[0] += x[k]
        S = 1 - comp.sum()
        x[k + 1] = b[k] * x[k] * S
        out = (1 - np.exp(-q)) * comp
        comp -= out
        comp[1:] += out[:-1]
    return x[burn * W:]


def objective(p, x, fit_c):
    d, r0 = np.exp(p[0]), p[1]
    c = np.exp(p[2]) if fit_c else 1.0
    n = len(x) - 1
    w = np.exp(-d / W)
    imm = lfilter([1], [1, -w], c * x[:-1]) + r0 * w ** np.arange(n)
    S = 1 - imm
    if S.min() <= 1e-3 or r0 < 0 or c > 5:
        return 1e3 * (1 + max(0, -S.min()) + max(0, -r0))
    lb = np.log(x[1:] / (x[:-1] * S)).reshape(-1, W)
    return np.sum((lb - lb.mean(0)) ** 2)


def fit(x, fit_c):
    best = None
    for d0 in (0.4, 1.0, 2.5):
        for r0 in (0.02, 0.3):
            p0 = [np.log(d0), r0] + ([np.log(.8)] if fit_c else [])
            r = minimize(objective, p0, args=(x, fit_c), method="Nelder-Mead", options=dict(maxiter=600, xatol=1e-5, fatol=1e-10))
            if best is None or r.fun < best.fun:
                best = r
    return 1 / np.exp(best.x[0]), (np.exp(best.x[2]) if fit_c else 1.0), np.sqrt(best.fun / (len(x) - 1 - W))


if __name__ == "__main__":
    start, runs = sys.argv[1], 60
    if start == "shape":        # no noise at all, wrong shape of the immunity curve
        for where in ("outbreak", "endemic"):
            for st in (1, 2, 3, 10):
                x = simulate(np.random.default_rng(0), 0.0, 0, where, 10, st)
                a, b = fit(x, False), fit(x, True)
                print(f"{where}, no noise, true Erlang-{st} mean 1 y: exponential fit gives {a[0]:.2f} y (leftover sd {a[2]:.4f}), "
                      f"with free reporting {b[0]:.2f} y, c={b[1]:.2f} (leftover sd {b[2]:.4f})", flush=True)
        sys.exit()
    if start == "observation":  # reported cases with independent weekly error, treated as exact
        for where in ("outbreak", "endemic"):
            for so in (0.03, 0.1):
                rng = np.random.default_rng(5)
                v = []
                for _ in range(30):
                    x = simulate(rng, 0.05, 0, where, 10)
                    v.append([fit(x * np.exp(so * rng.normal(size=len(x))), f)[0] for f in (False, True)])
                q = np.percentile(v, [5, 50, 95], axis=0)
                print(f"{where}, sd 0.05 in beta plus {so:.2f} weekly reporting error: reporting known {q[1,0]:.2f} [{q[0,0]:.2f},{q[2,0]:.2f}], "
                      f"unknown {q[1,1]:.2f} [{q[0,1]:.2f},{q[2,1]:.2f}]", flush=True)
        sys.exit()
    for s, rho, st in [(0.02, 0, 1), (0.05, 0, 1), (0.02, .96, 1), (0.05, .96, 1), (0.05, .96, 3)]:
        rng = np.random.default_rng(7)
        E = {False: [], True: []}
        for _ in range(runs):
            x = simulate(rng, s, rho, start, 10, st)
            for fc in E:
                E[fc].append(fit(x, fc)[0])
        q = {k: np.percentile(v, [5, 50, 95]) for k, v in E.items()}
        print(f"{start:9s} sd {s:.2f} corr.time {'none' if rho==0 else '~6 months'} true: {'exponential' if st==1 else 'Erlang-3'} 1 y | estimated immunity, "
              "median [5%%,95%%]: reporting known %.2f [%.2f,%.2f], unknown %.2f [%.2f,%.2f]" %
              (q[False][1], q[False][0], q[False][2], q[True][1], q[True][0], q[True][2]), flush=True)
