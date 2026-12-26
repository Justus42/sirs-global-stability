"""Float check of Theorem 2: solve the reduced problem (2), (2 tau) of SATZ.md directly as a fixed point on the circle (the author
steps in time with a Gaussian delay).  k(s)=6s(1-s) and the pushing map kappa_tau exactly as in SATZ.md; R far below 10^4."""
import numpy as np, sys
from multiprocessing import Pool
def solve(a):
    R, d, w, eps, tau, start = a; N = 2000; h = 2 / N; t = -1.25 + (np.arange(N) + .5) * h
    lag = (np.arange(N) + .5) * h; tri = np.maximum(1 - abs(lag - 1) / w, 0) / w
    f = (1 - d) * tri / (tri.sum() * h); e = np.exp(-np.pi * lag); f += d * e / (e.sum() * h)
    ff = np.fft.rfft(f) * h; sg = (np.arange(200) + .5) / 200; ks = 6 * sg * (1 - sg) / (6 * sg * (1 - sg)).sum()
    conv = lambda j: np.maximum(np.fft.irfft(np.fft.rfft(j) * ff * np.exp(-1j * np.pi * np.arange(N // 2 + 1) / N), N), 0)
    F = np.ones(N) * R / 2 if start == "flat" else np.where(abs(t) < .05, 1., 1e-60); F *= R / (F.sum() * h); j = F / R
    def js(F, j):
        cE = np.cumsum(F) * h
        for _ in range(400):
            r = conv(j) * h; s = 0.
            # periodic solution of s' = -Fs + r in closed form (positive terms only); v = value before the loss in the cell
            w1 = np.exp(cE - F * h); up = np.cumsum(r * w1) - r * w1 / 2; tot = (r * w1).sum()
            v = (up + tot / np.expm1(cE[-1])) / w1
            jn = v * -np.expm1(-F * h) / h; jn /= jn.sum() * h
            if abs(jn - j).sum() * h < 1e-11: return jn, v
            j = jn
        return j, v
    err = 1; c = 0
    for it in range(400):
        j, s = js(F, j); cum = np.cumsum(np.where(t > -.5, F, 0)) * h + t + .5; z = t[np.argmax((cum >= 1) & (t > -.5))]
        u = np.clip(t, z - tau * (z + 1.25), z + tau * (.75 - z)); ang = np.angle((j * np.exp(1j * np.pi * u)).sum() * (ks * np.exp(1j * np.pi * eps * sg)).sum()); v = ang / np.pi
        pos = (u[:, None] + eps * sg[None, :] - v + 1.25) / h - .5; i0 = np.floor(pos).astype(int); fr = pos - i0; m = (j * h)[:, None] * ks
        Fn = np.bincount((i0 % N).ravel(), ((1 - fr) * m).ravel(), N) + np.bincount(((i0 + 1) % N).ravel(), (fr * m).ravel(), N); Fn *= R / h
        err = abs(Fn - F).sum() * h / R; F = Fn; c = v / eps
        if err < 1e-9: break
    gap = F[abs(t) >= .125].sum() * h; S = s / (s * F).sum() / h
    psi = np.log((F.sum() * h / 2) / .5) + np.log(S).mean()        # ln<J/S>+<ln S>-ln<J>, scale invariant
    return (R, d, eps, tau, start), it + 1, err, gap / R, F.min() / R * 2, c, z, S.max(), psi
if __name__ == "__main__":
    jobs = [(12., 1e-6, 1 / 16, .1, 1., "pulse"), (12., 1e-6, 1 / 16, .1, .5, "pulse"), (12., 1e-6, 1 / 16, .1, .1, "pulse"), (30., 1e-10, 1 / 16, .05, 1., "pulse"), (12., .5, 1 / 16, .1, 1., "pulse")]
    print("R, delta, eps, tau | iterations, L1 change | gap mass/R, min F/mean | c, z, max s | Psi (<0: (*) fails)")
    with Pool(4) as p:
        for r in p.imap(solve, jobs): print(r[0], "| %d %.0e | %.1e %.1e | %.3f %.3f %.3f | %.4f" % r[1:], flush=True)
