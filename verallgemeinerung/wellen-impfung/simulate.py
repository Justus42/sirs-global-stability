"""Time simulation of the ODE chain model (independent of model.py) and leading
eigenvalue.  Time unit = infectious period D; G = T/D.  Columns in days use D."""
import sys
from multiprocessing import Pool
import numpy as np
from scipy.integrate import solve_ivp

def rhs(t, u, R0, G, m, p):
    s, i, r, v = u[0], u[1], u[2:2 + m], u[2 + m:]
    q = m / G; inf = R0 * s * i; d = np.empty_like(u)
    d[0] = -inf - p * s + q * (r[-1] + v[-1]); d[1] = inf - i
    d[2] = i - q * r[0]; d[3:2 + m] = q * (r[:-1] - r[1:])
    d[2 + m] = p * s - q * v[0]; d[3 + m:] = q * (v[:-1] - v[1:])
    return d

def eq(R0, G, m, p):
    y = (1 - (1 + p * G) / R0) / (1 + G)
    return np.r_[1 / R0, y, np.full(m, y * G / m), np.full(m, p / R0 * G / m)]

def leading(R0, G, m, p):
    u = eq(R0, G, m, p); n = len(u); J = np.zeros((n, n))
    # exact Jacobian: the right-hand side is quadratic, central differences are exact
    for j in range(n):
        e = np.zeros(n); e[j] = 1
        J[:, j] = (rhs(0, u + e, R0, G, m, p) - rhs(0, u - e, R0, G, m, p)) / 2
    ev = np.linalg.eigvals(J); ev = np.delete(ev, np.argmin(abs(ev)))
    return ev[np.argmax(ev.real)]

def job(a):
    name, D, G, m, R0, s = a; p = s * (R0 - 1) / G
    ev = leading(R0, G, m, p); u0 = eq(R0, G, m, p); ys = u0[1]
    u0 = u0.copy(); u0[0] += .5 * ys; u0[1] *= .5
    per = 2 * np.pi / abs(ev.imag) if ev.imag else np.nan
    end = max(60 * G, min(12 / abs(ev.real), 400 * G))
    sol = solve_ivp(rhs, (0, end), u0, method="LSODA", rtol=1e-9, atol=1e-14, args=(R0, G, m, p),
                    t_eval=np.linspace(end - 24 * G, end, 24000))
    i = sol.y[1]; pk = np.where((i[1:-1] > i[:-2]) & (i[1:-1] >= i[2:]))[0] + 1
    n = len(i) // 2; a, b = np.ptp(np.log(i[:n])), np.ptp(np.log(i[n:]))
    wave = b > .05
    kind = "WAVES " if wave and b > .98 * a else ("fading" if wave else "calm  ")
    if ev.real < 0 and kind == "WAVES ": kind = "WAVES although locally stable"
    T = np.diff(sol.t[pk]).mean() * D / 365 if wave and len(pk) > 1 else np.nan
    return (f"{name:6s} D={D} d T={G*D/365:4.2f} y CV={m**-.5:.2f} R0={R0:4.2f} effort={s:.2f} doses/person/y={p/R0*365/D:5.2f} "
            f"lead={ev.real*365/D:+7.3f}/y linear period={per*D/365:5.2f} y | "
            f"{kind} mean inf.={i.mean():.4f} peak={i.max():.4f} trough={i.min():.1e} period={T:5.2f} y")

if __name__ == "__main__":
    jobs = []
    for m in (1, 3, 6, 9, 16):
        for R0 in (2, 3, 8.2):
            for s in (0, .3, .6, .9): jobs.append(("covid", 7, 52, m, R0, s))
    for m in (3, 6, 9, 16):
        for s in (0, .3, .6, .9): jobs.append(("flu", 4.8, 380, m, 1.28, s))
    with Pool(4) as P:
        for l in P.imap(job, jobs, 1): print(l, flush=True)
