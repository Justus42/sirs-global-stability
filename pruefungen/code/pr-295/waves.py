"""Search for a second waning rate that explains the same p-year wave (p >= 2) with an annual beta.

Independent of the author's code.  If S2 = 1 - I2 - R2 belongs to another explanation with annual beta2, then S2/S is
annual, i.e. S2(t+1) S(t) = S2(t) S(t+1).  R2 = U + r exp(-D t) with U' = g I - D U, U(0) = 0, so the condition is LINEAR in
r (and in the reporting factor k).  For each D the best r follows from linear least squares, no local minima possible.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(20261226)
M = 200                                   # output points per year


def lbeta(t, q):
    c = q["c"]
    return sum(c[2*j]*np.cos(2*np.pi*(j+1)*t) + c[2*j+1]*np.sin(2*np.pi*(j+1)*t) for j in range(len(c)//2))


def scan(n, burn=240, steps=1000):
    """vectorised RK4 of (S, log I, R separately not needed) for n random parameter sets; return those with period 2..6 y"""
    g = 365 / rng.uniform(5, 25, n); d = 10 ** rng.uniform(-1.7, 0.3, n); R0 = 10 ** rng.uniform(.25, 1.2, n)
    amp = rng.uniform(.05, .45, n)
    c = rng.normal(size=(6, n)) * np.array([1, 1, .5, .5, .3, .3])[:, None]
    c *= amp / np.sqrt((c**2).sum(0))
    mu = np.zeros(n)
    dt = 1 / steps
    ts = np.arange(2*steps) * dt / 2
    B = R0*g*np.exp(sum(c[2*j]*np.cos(2*np.pi*(j+1)*ts[:, None]) + c[2*j+1]*np.sin(2*np.pi*(j+1)*ts[:, None]) for j in range(3)))
    s, l = 1/R0 * rng.uniform(.8, 1.2, n), np.log(rng.uniform(1e-4, 1e-2, n))

    def f(b, s, l):
        i = np.exp(l)
        return -b*s*i + d*(1-s-i), b*s - g
    snap = []
    for y in range(burn):
        for k in range(steps):
            b0, b1, b2 = B[2*k], B[2*k+1], B[(2*k+2) % (2*steps)]
            a1, m1 = f(b0, s, l); a2, m2 = f(b1, s+dt/2*a1, l+dt/2*m1)
            a3, m3 = f(b1, s+dt/2*a2, l+dt/2*m2); a4, m4 = f(b2, s+dt*a3, l+dt*m3)
            s = s + dt/6*(a1+2*a2+2*a3+a4); l = l + dt/6*(m1+2*m2+2*m3+m4)
        if y >= burn-13:
            snap.append((s.copy(), l.copy()))
    L = np.array([x[1] for x in snap]); out = []
    for j in range(n):
        x = L[:, j]
        if not np.isfinite(x).all() or x.min() < np.log(1e-9):
            continue
        for p in range(1, 7):
            if np.abs(x[p:] - x[:-p]).max() < 1e-7:
                if p > 1:
                    out.append(dict(p=p, g=g[j], d=d[j], R0=R0[j], c=c[:, j], s=s[j], l=l[j]))
                break
    return out


def orbit(q, years, Ds):
    """accurate integration together with U_D for all D"""
    Ds = np.asarray(Ds)

    def f(t, u):
        i = np.exp(u[1]); b = q["R0"]*q["g"]*np.exp(lbeta(t, q))
        return np.r_[-b*u[0]*i + q["d"]*(1-u[0]-i), b*u[0]-q["g"], q["g"]*i - Ds*u[2:]]
    t = np.arange(years*M+1) / M
    r = solve_ivp(f, (0, years), np.r_[q["s"], q["l"], 0*Ds], method="DOP853", rtol=1e-11, atol=1e-13, t_eval=t, max_step=.01)
    return t, r.y[0], np.exp(r.y[1]), r.y[2:]


def misfit(t, S, I, U, D, free_k=False):
    """best r (and k): rms over t of log[S2(t+1)S(t) / (S2(t)S(t+1))], and min S2"""
    w = np.exp(-D*t)
    S0, S1 = S[:-M], S[M:]
    cr = lambda x: x[M:]*S0 - x[:-M]*S1
    if free_k:
        A = np.c_[cr(I+U), cr(w)]; rhs = cr(np.ones_like(t))
        k, r = np.linalg.lstsq(A, rhs, rcond=None)[0]
    else:
        A = cr(w); rhs = cr(1-I-U)
        k, r = 1.0, A@rhs/(A@A)
    S2 = 1 - k*(I+U) - r*w
    if S2.min() <= 0:
        return np.inf, r, k, S2.min()
    q = np.log(S2[M:]*S0/(S2[:-M]*S1))
    return np.sqrt(np.mean(q**2)), r, k, S2.min()


if __name__ == "__main__":
    n = int(sys.argv[1])
    found = scan(n)
    print(f"{n} random (R0, gamma, delta, beta shape): {len(found)} waves with period 2..6 years:",
          {p: sum(q['p'] == p for q in found) for p in range(2, 7)})
    worst = []
    for q in found:
        f = np.r_[0.0, q["d"]*np.r_[np.geomspace(.02, .9, 25), .95, .99, 1, 1.01, 1.05, np.geomspace(1.1, 50, 30)]]
        t, S, I, U = orbit(q, q["p"]+1, f)
        P = (1-I)/S; DP = P[M:]-P[:-M]
        amp = np.sqrt(np.mean(np.log(S[M:]/S[:-M])**2))
        v = np.array([misfit(t, S, I, U[j], f[j])[0] for j in range(len(f))])
        true = v[np.argmin(np.abs(f-q["d"]))]
        o = np.abs(f/q["d"]-1) > 1e-9
        ratio = v[o] / amp / np.minimum(1, np.abs(np.log(np.maximum(f[o], 1e-3*q["d"])/q["d"])))
        worst.append((ratio.min(), f[o][np.argmin(ratio)]/q["d"], q["p"], true, amp, DP.min(), DP.max(), np.isfinite(v[o]).sum(), 1/q["d"], q["R0"], 365/q["g"]))
    W = np.array(worst)
    print("true rate: largest misfit %.1e" % W[:, 3].max())
    print("sign change of DP in every wave:", bool(((W[:, 5] < 0) & (W[:, 6] > 0)).all()))
    print("other rates 0, 0.02..50 x delta: smallest relative misfit over all waves %.3g  (misfit / biennial amplitude / min(1,|log ratio|))" % W[:, 0].min())
    for w in W[np.argsort(W[:, 0])[:6]]:
        print("   closest: rel. misfit %.3f at delta2/delta=%.3g, period %d, immunity %.2f y, R0 %.2f, 1/gamma %.0f d" % (w[0], w[1], w[2], w[8], w[9], w[10]))
