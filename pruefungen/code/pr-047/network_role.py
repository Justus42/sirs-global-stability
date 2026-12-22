"""Role of the network, three equal stages of rate 1: directed rings of identical cities, own code.

Mode with angle a: lambda + gamma + F (1 + gamma P(lambda)) = gamma (1 - s + s e^{ia}), F = gamma (R0-1)/(1+3 gamma).
Usage: network_role.py example | scan
"""
import sys
from fractions import Fraction as Q

import numpy as np


def coeffs(gamma, r0, s, a):
    """Quartic (highest first) of a ring mode: (lambda + F - gamma s (e^{ia}-1)) (1+lambda)^3 + F gamma (3 + 3 lambda + lambda^2)."""
    F = gamma * (r0 - 1) / (1 + 3 * gamma)
    c = F - gamma * s * (np.exp(1j * a) - 1)
    one = np.ones_like(c)
    out = np.stack(np.broadcast_arrays(one, 3 + c, 3 + 3 * c, 1 + 3 * c, c), -1).astype(complex)
    out[..., 2] += F * gamma
    out[..., 3] += 3 * F * gamma
    out[..., 4] += 3 * F * gamma
    return out


def growth(gamma, r0, s, a):
    c = coeffs(gamma, r0, s, a)
    M = np.zeros(c.shape[:-1] + (4, 4), complex)
    M[..., 0, :] = -c[..., 1:]
    M[..., [1, 2, 3], [0, 1, 2]] = 1
    return np.linalg.eigvals(M).real.max(-1)


def full_ring(gamma, r0, s, n):
    """Growth rate from the full 4n x 4n Jacobian, no Fourier modes."""
    beta = gamma * r0
    W = beta * ((1 - s) * np.eye(n) + s * np.roll(np.eye(n), 1, 1))
    x, y = 1 / r0, (1 - 1 / r0) / (1 + 3 * gamma)
    f = W @ np.full(n, y)
    J = np.zeros((4 * n, 4 * n))
    J[:n, :n] = x * W - np.diag(f + gamma)
    for k in range(1, 4):
        J[:n, k * n:(k + 1) * n] = -np.diag(f)
        J[k * n:(k + 1) * n, k * n:(k + 1) * n] = -np.eye(n)
        J[k * n:(k + 1) * n, (k - 1) * n:k * n] = np.eye(n) * (gamma if k == 1 else 1)
    return np.linalg.eigvals(J).real.max()


def example():
    import mpmath as mp
    from three_stages_exact import city, right_roots
    n = right_roots(city(1008, 1000, (1, 1, 1))[1])
    print("gamma=1000, R0=1.008, one city with all contacts at home: roots in the right half-plane, exact:", n)
    print("  largest real part %.6f" % growth(1000.0, 1.008, 0.0, 0.0))
    print("  city of the ring without its neighbour: contacts at home give R0 = 0.98*1.008 = %s" % (Q(98, 100) * Q(1008, 1000)))
    print("ring of 200, share 0.02: full 800x800 Jacobian, growth rate %.6f" % full_ring(1000.0, 1.008, 0.02, 200))
    n = right_roots(city(Q(10082, 10), 1000, (1, 1, 1))[1])
    print("gamma=1000, R0=1.0082: closed city, roots in the right half-plane, exact: %d; ring of 60, share 7.3e-4, growth rate %.6f"
          % (n, full_ring(1000.0, 1.0082, 7.3e-4, 60)))
    # certified: disc of radius 4|p/p'| around an approximate root of the mode j contains a root
    best = max(range(200), key=lambda j: growth(1000.0, 1.008, 0.02, 2 * np.pi * j / 200))
    mp.iv.dps = 40
    mp.mp.dps = 40
    a = 2 * mp.iv.pi * best / 200
    g, r0, s = mp.iv.mpf(1000), mp.iv.mpf(1008) / 1000, mp.iv.mpf(2) / 100
    F = g * (r0 - 1) / (1 + 3 * g)
    c = mp.iv.mpc(F - g * s * (mp.iv.cos(a) - 1), -g * s * mp.iv.sin(a))
    p = [mp.iv.mpc(1), 3 + c, 3 + 3 * c + F * g, 1 + 3 * c + 3 * F * g, c + 3 * F * g]
    approx = max(np.roots(coeffs(1000.0, 1.008, 0.02, 2 * np.pi * best / 200)), key=lambda z: z.real)
    z = mp.iv.mpc(mp.mpf(approx.real), mp.mpf(approx.imag))
    v = dv = mp.iv.mpc(0)
    for k in p:
        dv = dv * z + v
        v = v * z + k
    r2 = 16 * (v.real**2 + v.imag**2) / (dv.real**2 + dv.imag**2)
    print("  mode %d: root within %s of %.8f + %.8f i (interval arithmetic)" % (best, mp.nstr(mp.sqrt(r2.b), 3), approx.real, approx.imag))
    assert mp.sqrt(r2.b) < approx.real / 1000


def scan():
    """Shortest directed ring that is unstable although the closed city (share 0) is stable.

    On the boundary lambda = i w the mode equation reads u + i v = gamma s (e^{ia}-1), u = F(1+gamma Re P), v = w + F gamma Im P,
    and e^{ia}-1 has the phase pi/2 + a/2.  So a crossing at angle a needs tan(a/2) = -u/|v| and s = |u+iv|/(2 gamma sin(a/2)) <= 1.
    The largest such angle over all F with a stable closed city gives the shortest ring, 2 pi/a cities.
    """
    P = lambda w: (1 - (1 + 1j * w) ** -3) / (1j * w)
    for gamma in (109.0, 120.0, 150.0, 200.0, 300.0, 1000.0, 3000.0, 1e4, 1e6):
        w = np.sqrt(3) * (1 + np.logspace(-6, 2, 4001))
        pw = P(w)
        # closed city: crossings where 1 + gamma Re P = 0, there F = w/(gamma |Im P|)
        h = lambda w: 1 + gamma * P(w).real
        ends = []
        for lo, hi in ((np.sqrt(3) * (1 + 1e-12), np.sqrt(5)), (1e4, np.sqrt(5))):
            for _ in range(200):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if h(mid) > 0 else (lo, mid)
            ends.append(lo / (gamma * -P(lo).imag))
        F = np.r_[ends[0] * (1 - np.logspace(-6, -0.001, 1500)), ends[1] * (1 + np.logspace(-6, 3, 1500))]
        u = F[:, None] * (1 + gamma * pw.real)
        v = w + F[:, None] * gamma * pw.imag
        a = np.where(u < 0, 2 * np.arctan2(-u, abs(v)), 0)
        s = abs(u + 1j * v) / (2 * gamma * np.sin(np.maximum(a, 1e-300) / 2))
        a = np.where(s <= 1, a, 0)
        i = np.unravel_index(a.argmax(), a.shape)
        n = int(np.ceil(2 * np.pi / a[i]))
        r0 = 1 + F[i[0]] * (1 + 3 * gamma) / gamma
        # confirm with the growth rates of the ring modes themselves, on a grid of R0 and shares around the predicted point
        sh = s[i] * np.linspace(0.3, 3, 1001)
        rr = 1 + (r0 - 1) * (1 + np.linspace(-0.02, 0.02, 41))
        rr = rr[growth(gamma, rr, 0.0, 0.0) < 0]
        best = lambda n: max((growth(gamma, rr[:, None], sh[None, :], 2 * np.pi * j / n).max() for j in (1, 2, -1, -2)))
        g_n, g_m = best(n), best(n - 1)
        window = [1 + e * (1 + 3 * gamma) / gamma for e in ends]
        print("gamma=%-7g closed city unstable for R0 in (%.5f, %.5f); shortest unstable ring %d cities (R0=%.5f, share=%.1e): "
              "growth %.1e with %d, %.1e with %d cities"
              % (gamma, *window, n, r0, s[i], g_n, n, g_m, n - 1))


if __name__ == "__main__":
    {"example": example, "scan": scan}[sys.argv[1]]()
