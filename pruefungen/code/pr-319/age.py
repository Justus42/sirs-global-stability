"""Age model of PR 319, section 6: own quadrature. b = b0 + b1 a on [0,1], H = a(1-a) c + H0 (1-a), rates lambda = J b, w, v.
(i) k'(0) by differences against (9), monotonicity of k when b' >= -w b, also with random smooth v.
(ii) statement C: jump of k' at the birthday against Delta; fast mode against 2 k(0) x = -B + Delta e^{-x a1} cos(theta a1)
with theta = Omega (as written in SATZ.md) and with theta = Im z (what the derivation gives)."""
import numpy as np
n = 4000; h = 1 / n; e = np.arange(n + 1) * h


def model(J, w, b, H, v, a1=None, q=0.):
    haz = J * b + w + v; cum = np.append(0, np.cumsum((haz[1:] + haz[:-1]) / 2) * h)
    j1 = int(round(a1 * n)) if a1 else None
    fac = np.where(np.arange(n + 1) >= j1, 1 - q, 1.) if a1 else np.ones(n + 1)
    # s(a) = D(0,a) + w int_0^a D(t,a) dt with D(t,a) = exp(cum t - cum a) fac(a)/fac(t); left and right value at the birthday
    I = np.append(0, np.cumsum((np.exp(cum[1:]) / fac[:-1] + np.exp(cum[:-1]) / fac[:-1]) / 2) * h)
    s = np.exp(-cum) * fac * (1 + w * I)
    norm = ((H * b * s)[1:] + (H * b * s)[:-1]).sum() * h / 2; H = H / norm
    k = np.zeros(n + 1); u = b * s * np.exp(cum) / fac; y = H * b * np.exp(-cum) * fac
    for c in range(n + 1):
        t = u[:n + 1 - c] * y[c:]; k[c] = (t.sum() - (t[0] + t[-1]) / 2) * h if c < n else 0
    return k, s, H, cum


if __name__ == "__main__":
    print(__doc__)
    r = np.random.default_rng(1); worst = 0; mono = 0; low = 9.
    for _ in range(200):
        w, J, b0 = np.exp(r.uniform(-2, 2)), np.exp(r.uniform(-2, 2)), 1.; rate = w * r.uniform(-1, 1)
        b = b0 * np.exp(rate * e); H = 3 * r.random() * e * (1 - e) + r.random() * (1 - e)
        v = r.uniform(0, 6) * np.exp(-((e - r.random()) / r.uniform(.05, .3)) ** 2)
        k, s, H, _ = model(J, w, b, H, v)
        t = H * b * (w * b + rate * b * s); B = H[0] * b[0] ** 2 + (t.sum() - (t[0] + t[-1]) / 2) * h
        worst = max(worst, abs((-3 * k[0] + 4 * k[1] - k[2]) / (2 * h) / -B - 1)); mono += bool((np.diff(k) <= 1e-12).all()); low = min(low, B)
    print(f"(i) 200 random cases with b' >= -w b: largest relative error of (9) {worst:.1e}, k decreasing in {mono}, smallest B {low:.3g}")
    w, J, q, a1 = .02, .3, .9, .3
    b = np.ones(n + 1); H = .1 * (1 - e) + 4 * e * (1 - e); k, s, H, cum = model(J, w, b, H, 0 * e, a1, q)
    B = H[0] + w * (H.sum() - (H[0] + H[-1]) / 2) * h; j = int(a1 * n); D = q * H[j] * np.exp(-cum[j])
    print(f"(ii) B={B:.4f} (from k: {-(-3*k[0]+4*k[1]-k[2])/(2*h):.4f}), Delta={D:.4f}, jump of k' {(k[j+2]-k[j+1])/h-(k[j-1]-k[j-2])/h:.4f}, k(0)={k[0]:.4f}")
    lag = e; W = np.full(n + 1, h); W[[0, -1]] = h / 2
    for x in (40.0, 40.25, 40.5, 40.75):                          # Omega a1 / (2 pi) = x
        Om = 2 * np.pi * x / a1; g = Om ** 2 / k[0]
        # piecewise linear k: exact transform, no aliasing at high frequency
        def f(z, d=np.diff(k) / h):
            E = np.exp(-z * lag); return z + g * (k[0] / z + (d * (E[:-1] - E[1:])).sum() / z ** 2)
        z = 1j * Om
        for _ in range(100):
            st = f(z) / ((f(z + 1e-4) - f(z - 1e-4)) / 2e-4); z -= st * min(1, 1 / abs(st))
        rhs = [(-B + D * np.exp(-z.real * a1) * np.cos(t * a1)) / 2 / k[0] for t in (Om, z.imag)]
        print(f"    Omega a1/2pi={x}: Re z {z.real:+.4f}, Im z - Omega {z.imag-Om:+.4f}; formula with Omega {rhs[0]:+.4f}, with Im z {rhs[1]:+.4f}")
