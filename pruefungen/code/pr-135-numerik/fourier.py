"""Task 2, method 2: the wave as a nonlinear equation between Fourier series, for ONE pair, without time stepping.

With the incidences a = p_M phi_M and b = p_C phi_C (1 at equilibrium) each city is linear, so
x, y, z are a, b times explicit transfer functions. What remains is
    a = P_M[a] * shift(V_C[b]) ,      b = P_C[b] * V_M[a] ,      shift = advance by period/n.
Unknowns: samples of a and b on N points and the period T. The small rates enter only through
L = gamma muR + delta muI + muI muR, so nothing cancels.
Usage: fourier.py N [N ...]     the first N starts from the given start values, the others from the previous result
"""
import sys

import mpmath as mp
import numpy as np
from scipy.linalg import lu_factor, lu_solve

from common import start_state
from model import derived, equilibrium, load

LD = np.longdouble


def digits(T):
    return np.format_float_positional(T, precision=18, unique=False)


class Pair:
    """Normalised coefficients (p = x/x*, v = y/y*, u = z/z*) in long double."""

    def __init__(self, n, M, C, wM, wC):
        mp.mp.dps = 40
        self.n = n
        self.eq = equilibrium(M, C, wM, wC)
        self.city = []
        for name, c in (("M", M), ("C", C)):
            x, y, z = self.eq[name]
            r, e, L, _, _ = derived(c)
            gd = c["gamma"] * c["delta"]
            # p~ = -(J/x*) [s^2+(r+e)s+L]/((s+a)(s+r)(s+e)) , v~ = r/(s+r) , u~ = r e/((s+r)(s+e)) per unit of J/J*-1
            self.city.append([LD(mp.nstr(v, 30)) for v in (c["muS"], r, e, L, self.eq[name + "_F"], gd)])

    def transfer(self, i, s):
        a, r, e, L, F, _ = self.city[i]
        den = (s + r) * (s + e)
        return -F * (s * s + (r + e) * s + L) / ((s + a) * den), r / (s + r), r * e / den


def solve(pair, a, b, T, tol=1e-16, maxit=60, verbose=True):
    """Newton with a dense double Jacobian and long double residuals. Returns a, b, T, history."""
    N, n = len(a), pair.n
    om = 2 * LD(mp.nstr(mp.pi, 30)) * np.arange(N // 2 + 1).astype(LD)
    hist = []
    lu = None
    phase = np.cos(2 * np.pi * np.arange(N) / N), np.sin(2 * np.pi * np.arange(N) / N)
    ref = None

    def conv(h, f):
        g = np.fft.rfft(f) * h
        g[-1] = g[-1].real
        return np.fft.irfft(g, N)

    def kernels(T):
        s = 1j * om / T
        hp, hv, _ = pair.transfer(0, s)
        hq, hw, _ = pair.transfer(1, s)
        return hp, hv, hq, hw * np.exp(1j * om / n)

    def parts(a, b, T):
        hp, hv, hq, hw = kernels(T)
        return 1 + conv(hp, a - 1), conv(hv, a), 1 + conv(hq, b - 1), conv(hw, b)

    def residual(a, b, T):
        p, v, q, w = parts(a, b, T)
        return np.concatenate([a - p * w, b - q * v])

    def circulant(h):
        c = conv(h, np.eye(1, N, dtype=LD)[0]).astype(float)
        return c[(np.arange(N)[:, None] - np.arange(N)[None]) % N]

    # phase condition: the first Fourier coefficient of b keeps its angle
    ang = np.angle(np.sum(b.astype(float) * (phase[0] - 1j * phase[1])))
    row = -(np.sin(ang) * phase[0] + np.cos(ang) * phase[1])
    for it in range(maxit):
        R = np.append(residual(a, b, T), LD(0))
        g = float(abs(R).max())
        if lu is None or it < 12 and g > 1e-9:
            p, v, q, w = (x.astype(float) for x in parts(a, b, T))
            hp, hv, hq, hw = kernels(T)
            J = np.zeros((2 * N + 1, 2 * N + 1))
            J[:N, :N] = np.eye(N) - w[:, None] * circulant(hp)
            J[:N, N:2 * N] = -p[:, None] * circulant(hw)
            J[N:2 * N, :N] = -q[:, None] * circulant(hv)
            J[N:2 * N, N:2 * N] = np.eye(N) - v[:, None] * circulant(hq)
            dT = LD(1e-7)
            J[:2 * N, -1] = ((residual(a, b, T + dT) - residual(a, b, T - dT)) / (2 * dT)).astype(float)
            J[-1, N:2 * N] = row
            lu = lu_factor(J, overwrite_a=True, check_finite=False)
        d = lu_solve(lu, (R / LD(g)).astype(float)).astype(LD) * LD(g)
        size = float(abs(d).max())
        lam = LD(min(1.0, 0.5 / size))
        a, b, T = a - lam * d[:N], b - lam * d[N:2 * N], T - lam * d[-1]
        hist.append((g, size))
        if verbose:
            print(f"   N={N} it {it}: residual {g:.2e} step {size:.2e} period {digits(T)}", flush=True)
        if size < tol or not np.isfinite(size):
            break
        if size < 1e-11 and len(hist) > 1 and size > 0.2 * hist[-2][1]:
            break  # rounding level reached
    return a, b, T, hist


def states(pair, a, b, T):
    """p, v, u of M and C on the grid (C not shifted)."""
    N = len(a)
    s = 2j * LD(mp.nstr(mp.pi, 30)) * np.arange(N // 2 + 1).astype(LD) / T
    out = []
    for i, f in ((0, a), (1, b)):
        for k, h in enumerate(pair.transfer(i, s)):
            g = np.fft.rfft(f - 1) * h
            g[-1] = g[-1].real
            out.append(1 + np.fft.irfft(g, N))
    return out


def resample(f, N):
    g = np.fft.rfft(f)
    m = N // 2 + 1
    g = np.concatenate([g, np.zeros(max(0, m - len(g)), g.dtype)])[:m]
    return np.fft.irfft(g, N) * LD(N) / LD(len(f))


def initial(N, n=400):
    """Incidences from the given start values: pair j at time 0 is pair 0 at time -j/n."""
    data = load()
    pair = Pair(*data)
    from common import scales
    X = np.array([LD(mp.nstr(v, 25)) for v in start_state(scales(pair.eq))]).reshape(n, 6)
    a = X[:, 0] * np.roll(X[:, 4], 1)
    b = X[:, 3] * X[:, 1]
    a, b = np.roll(a[::-1], 1), np.roll(b[::-1], 1)  # index j -> time -j/n
    return pair, resample(a, N), resample(b, N)


if __name__ == "__main__":
    sizes = [int(v) for v in sys.argv[1:]]
    pair, a, b = initial(sizes[0])
    T = LD(1)
    for N in sizes:
        a, b, T, _ = solve(pair, resample(a, N), resample(b, N), T)
        sp = abs(np.fft.rfft(b)) / N
        st = states(pair, a, b, T)
        print(f"N={N}: period {digits(T)}  last Fourier coefficients of b {float(sp[-5:].max()):.1e}", flush=True)
        for nm, f in zip(("x_M", "y_M", "z_M", "x_C", "y_C", "z_C"), st):
            g = resample(f, 16 * N) if N < 9000 else f
            print(f"   {nm}/equilibrium: min {g.min():.15f}  max {g.max():.15f}")
        np.savez(f"/tmp/pr135-build/fourier_{N}.npz", a=a, b=b, T=T)
