"""Two annual waves side by side?  Hysteresis test: follow the annual wave through a slow sweep of
the year length T, once upwards and once downwards, near the resonance T = T0.  Where both sweeps
end in different T-periodic waves, two stable annual waves coexist.
Found missing by the review (pruefungen/pr-304.md); cosine.py, limit.py and walk.py cannot see it."""
from multiprocessing import Pool
import numpy as np
from cosine import period_map
from limit import pmap


def newton(P, u, x):
    for _ in range(12):
        q = P(u, x)
        A = np.array([[q[2] - 1, q[3]], [q[4], q[5] - 1]])
        d = np.linalg.solve(A, [u - q[0], x - q[1]])
        if not np.isfinite(d).all() or abs(d[0]) > 1.5:
            return None
        u += d[0]; x += d[1]
        if abs(d).sum() < 1e-10:
            q = P(u, x)
            m = max(abs(np.linalg.eigvals([[q[2], q[3]], [q[4], q[5]]])))
            return u, x, m
    return None


def sweep(P, Ts, u, x):
    """P(T) -> period map.  Settles by plain iteration after every jump."""
    out = []
    for T in Ts:
        p = P(T); n = None
        for k in range(6):                      # iterate first: keeps to the stable branch
            q = p(u, x); u, x = q[0], q[1]
        for tries in range(25):
            n = newton(p, u, x)
            if n and n[2] < 1 and abs(n[0] - u) < 0.15:
                break
            n = None
            for k in range(20):
                q = p(u, x); u, x = q[0], q[1]
        if n:
            u, x = n[0], n[1]
        out.append(n)
    return out


def two(P, T0, u0, x0, m=90):
    Ts = T0 * np.linspace(0.97, 1.35, m)
    a = sweep(P, Ts, u0, x0); b = sweep(P, Ts[::-1], u0, x0)[::-1]
    best = None
    for T, p, q in zip(Ts, a, b):
        if p and q and abs(p[0] - q[0]) + abs(p[1] - q[1]) > 0.02:
            d = abs(p[0] - q[0])
            if best is None or d > best[0]:
                best = (d, T, p, q)
    return best


def full(R, c, eps):
    i = (1 - 1 / R) / (1 + c)
    return two(lambda T: (lambda u, r: period_map(u, r, R, c, eps, T, 2.0)),
               2 * np.pi / np.sqrt(c * (R - 1)), np.log(i), c * i)


def threshold(eps):
    Rs = 1 + np.geomspace(0.06, 1.0, 9)
    lo, hi, w = 0.8, 5.0, None
    for _ in range(6):
        K = (lo + hi) / 2
        f = [(R, b) for R in Rs for b in [full(R, K / eps, eps)] if b]
        if f:
            hi, w = K, f[0]
        else:
            lo = K
    return eps, lo, hi, w


def limit(a):
    K, rho = a
    return K, rho, two(lambda T: (lambda u, x: pmap(u, x, rho, K, T, 200)),
                       2 * np.pi / np.sqrt(rho), np.log(rho), rho, 400)


if __name__ == "__main__":
    with Pool(4) as p:
        print("full model: smallest eps*g/w with two stable annual waves", flush=True)
        for eps, lo, hi, w in p.imap(threshold, (.001, .003, .005, .01, .012, .015, .02), chunksize=1):
            s = "none found up to 5" if w is None else (
                f"none at {lo:.2f}, two at {hi:.2f} (g/w={hi/eps:.0f}), e.g. R0={w[0]:.3f} T*w={w[1][1]:.5f} "
                f"i(0)={np.exp(w[1][2][0]):.4g} / {np.exp(w[1][3][0]):.4g} multipliers {w[1][2][2]:.3f} {w[1][3][2]:.3f}")
            print(f"eps={eps}: {s}", flush=True)
        print("limit equation of limit.py")
        for K, rho, b in p.imap(limit, [(1.5, 80), (1.5, 200), (1., 350), (1., 900), (.5, 4000), (.5, 12000)]):
            print(f"K={K} rho={rho} K*rho^(1/4)={K*rho**.25:.2f}: " + ("one wave" if b is None else
                  f"two stable waves at T/T0={b[1]*np.sqrt(rho)/2/np.pi:.3f}, u(0)-log(rho) = "
                  f"{b[2][0]-np.log(rho):.3f} / {b[3][0]-np.log(rho):.3f}"), flush=True)
