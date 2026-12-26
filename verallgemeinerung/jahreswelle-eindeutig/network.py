"""Cities with equal constant rates g = c, w = 1 and a T-periodic contact matrix beta_kl(t) > 0.
For g > 2w the periodic wave can be unstable.  Ring of m cities; city k lives the same course as
city 0, shifted by k*D (T = m*D).  Force of infection: short pulses (width eta) at phases a_j plus
a small constant floor.  During a pulse a city is infected (almost) only by the city whose phase is
then t0.  Linear test (growth over one shift D) and a full nonlinear simulation."""
import sys
import numpy as np
from numba import njit
from scipy.optimize import minimize


def gain(z, a, t0, c):
    """d log i(t0) / d log(force), for pulses z_j at a_j, start s = 1."""
    s, i, r, j, rho, t = 1., 0., 0., 0., 0., a[0]
    def pause(d, i, r, j, rho):
        e, f = np.exp(-c * d), np.exp(-d)
        k = c / (c - 1) * (f - e)
        return i * e, r * f + i * k, j * e, rho * f + j * k
    for zz, aa in zip(z, a):
        i, r, j, rho = pause(aa - t, i, r, j, rho); t = aa
        s = 1 - i - r; p = j + rho
        e = np.exp(-zz); p = e * (p + s * zz); s *= e
        i = 1 - s - r; j = p - rho
    i, r, j, rho = pause(t0 - t, i, r, j, rho)
    return j / i


def design(c, seed=0):
    g = np.random.default_rng(seed); best = (0, None)
    def f(y):
        z = np.exp(np.clip(y[:3], -8, 3.4)); d = np.exp(np.clip(y[3:], -3, 2.6))
        a = np.array([0, d[0], d[0] + d[1]])
        return -gain(z, a, a[2] + 0.05, c)
    for _ in range(40):
        r = minimize(f, g.uniform(-1.5, 1.5, 5), method="Nelder-Mead", options=dict(maxiter=3000))
        if r.fun < best[0]:
            best = (r.fun, r.x)
    y = best[1]
    return -best[0], np.exp(np.clip(y[:3], -8, 3.4)), np.exp(np.clip(y[3:], -3, 2.6))


@njit(cache=True)
def simulate(I, R, lam, src, istar, floor, c, m, N, n, periods, h):
    """n steps per shift, N = m n per period.  lam[q]: force at step q (constant on steps);
    src[q]: offset of the source city, -1 = all cities equally (floor).
    istar: periodic course at half steps (2N).  beta_kl = lam_k * share / istar_l."""
    norms = np.empty(periods * m)
    F0 = np.empty(m)
    for b in range(periods * m):
        for q0 in range(n):
            q = b * n + q0
            K = np.zeros((4, 2, m)); X = np.zeros((2, m))
            for st in range(4):
                cc = 0. if st == 0 else (0.5 if st < 3 else 1.)
                half = 0 if st == 0 else (1 if st < 3 else 2)
                for k in range(m):
                    X[0, k] = I[k] + (cc * h * K[st - 1, 0, k] if st else 0.)
                    X[1, k] = R[k] + (cc * h * K[st - 1, 1, k] if st else 0.)
                avg = 0.
                for k in range(m):
                    F0[k] = X[0, k] / istar[(2 * (q + k * n) + half) % (2 * N)]
                    avg += F0[k] / m
                for k in range(m):
                    ph = (q + k * n) % N
                    f = floor * avg
                    if src[ph] >= 0:
                        f += (lam[ph] - floor) * F0[(k + src[ph]) % m]
                    s = 1 - X[0, k] - X[1, k]
                    K[st, 0, k] = f * s - c * X[0, k]
                    K[st, 1, k] = c * X[0, k] - X[1, k]
            for k in range(m):
                I[k] += h / 6 * (K[0, 0, k] + 2 * K[1, 0, k] + 2 * K[2, 0, k] + K[3, 0, k])
                R[k] += h / 6 * (K[0, 1, k] + 2 * K[1, 1, k] + 2 * K[2, 1, k] + K[3, 1, k])
        d = 0.
        for k in range(m):
            e = abs(np.log(I[k] / istar[(2 * ((b + 1) * n + k * n)) % (2 * N)]))
            if not e <= d:      # also passes nan on
                d = e
        norms[b] = d
    return norms


def build(z, k, D, m, n, floor):
    """Pulses start at phases (0, k1, k1 + k2) D and last n/10 steps; the source city is the one
    that is D/2 (mod D) past its last pulse, at phase t0 = (k1 + k2 + 1/2) D."""
    N, h, w = m * n, D / n, n // 10
    lam, src = np.full(N, floor), np.full(N, -1)
    for zz, kk in zip(z, (0, k[0], k[0] + k[1])):
        lam[kk * n:kk * n + w] = floor + zz / (w * h)
        # receiving city sits at phase kk D + small, its source must sit at phase t0 + small
        src[kk * n:kk * n + w] = 2 * (k[0] + k[1] - kk) + 1
    return N, h, lam, src


def course(lam, h, c):
    """Periodic (i, r) at half steps for the prescribed force."""
    x = np.array([0.01, 0.1]); N = len(lam); out = np.empty((2 * N, 2))
    def f(x, l):
        return np.array([l * (1 - x[0] - x[1]) - c * x[0], c * x[0] - x[1]])
    for rep in range(3):
        for q in range(N):
            for u in range(2):
                out[2 * q + u] = x
                g, l = h / 2, lam[q]
                A = f(x, l); B = f(x + g / 2 * A, l); C = f(x + g / 2 * B, l)
                x = x + g / 6 * (A + 2 * B + 2 * C + f(x + g * C, l))
    return out


def grid_design(c, D):
    """Best pulse strengths when the pauses are multiples of D; z <= 8 keeps the ODE harmless."""
    best = (0,)
    for k1 in range(1, 4):
        for k2 in range(1, 12):
            f = lambda y: -gain(np.exp(np.clip(y, -8, 2.08)), (0, k1 * D, (k1 + k2) * D),
                                (k1 + k2 + .5) * D, c)
            r = minimize(f, (0., 2., -3.), method="Nelder-Mead")
            if -r.fun > best[0]:
                best = (-r.fun, (k1, k2), np.exp(np.clip(r.x, -8, 2.08)))
    return best


def test(c, k, z, D, T, n, floor, periods, amp):
    """Cities at phases l D/2, l = 0 .. m-1.  Returns max_k |log(I_k / wave)| per shift."""
    m = int(round(2 * T / D)); h2 = D / 2
    N, h, lam, src = build(z, (2 * k[0], 2 * k[1]), h2, m, n, floor)
    # phases above are in units of h2: pulses at 0, 2k1, 2(k1+k2); t0 = 2(k1+k2) + 1
    K = 2 * (k[0] + k[1])
    for kk in (0, 2 * k[0], K):
        src[kk * n:kk * n + n // 10] = K + 1 - kk
    co = course(lam, h, c)
    I = np.array([co[2 * l * n, 0] for l in range(m)]) * np.exp(amp)
    R = np.array([co[2 * l * n, 1] for l in range(m)])
    return m, simulate(I, R, lam, src, co[:, 0].copy(), floor, c, m, N, n, periods, h), co


if __name__ == "__main__":
    np.set_printoptions(precision=4, suppress=True)
    for c in (2.0, 2.5, 3.0, 4.0, 10., 30., 100.):
        G, z, d = design(c)
        print(f"g/w={c}: largest static gain found {G:.6f}  pulses {z} pauses {d}", flush=True)
    # unstable below the one-city threshold (about 8.2); g/w = 2 with the same contacts: control
    from multiprocessing import Pool
    c, D, T = 6., 0.3, 12.
    G, k, z = grid_design(c, D)
    print(f"grid design g/w={c}: gain {G:.6f} pauses {k[0]*D:.2f} {k[1]*D:.2f} pulses {z}")
    jobs = [(cc, fl, nn) for cc, fl in ((c, 1e-4), (c, 1e-6), (c, 1e-8), (2., 1e-8))
            for nn in (100, 200)]
    P = 30
    with Pool(4) as p:
        for a, (m, x, co) in zip(jobs, p.starmap(test, [(cc, k, z, D, T, nn, fl, P, 1e-2)
                                                        for cc, fl, nn in jobs], chunksize=1)):
            y = [x[q * m:(q + 1) * m].max() for q in range(P)]
            print(f"g/w={a[0]} floor={a[1]} cities={m} steps={a[2]} start=0.01: max |log(I/wave)| in period "
                  f"1,5,10,15,30 (nan: step too coarse): {['%.2e' % y[q] for q in (0, 4, 9, 14, 29)]}  "
                  f"wave i {co[:,0].min():.1e}..{co[:,0].max():.2f}", flush=True)
