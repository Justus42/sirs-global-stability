"""Independent count of the multipliers with |mu| > exp(s T): argument principle in Fourier space (one pair, no time map).

Perturbations of the ring split into w_j(t) = lambda^j w_0(t - j T/n); w_0 = e^{sigma t} * (T-periodic), and the previous
pair gives omega^-k w_0(t + T/n), k = 0..n-1.  K(sigma) = shift * L_C * L_M maps a T-periodic v_C to itself (L = response of one
driven city).  sigma is an exponent with pattern k iff det(1 - omega^-k K(sigma)) = 0.  The determinant is analytic
except where a driven city alone has the exponent sigma.  On Re sigma = s, Im sigma from 0 to 2 pi/T, summed over k:
   winding = zeros - poles with Re sigma > s    (orientation: from top to bottom, right half plane on the left side)
usage: winding.py wave.npy N s points [KM]"""
import sys, numpy as np, scipy.linalg as sl
from fourier import *
X = np.load(sys.argv[1]); N = int(sys.argv[2]); s0 = float(sys.argv[3]); Q = int(sys.argv[4])
X = resample(X, N); W = Wave(N, pars()); T = X[-1]; st = W.state(X); k = np.fft.fftfreq(N, 1 / N); w = 2 * np.pi * k / T
KM = int(sys.argv[5]) if len(sys.argv) > 5 else 400
sel = np.concatenate([np.arange(KM + 1), np.arange(N - KM, N)]); E = np.exp(2j * np.pi * np.outer(np.arange(N), k[sel]) / N)  # low modes
circc = lambda c: sl.circulant(np.fft.ifft(c))
def L(par, p, ph, sig):
    """delta v = L delta phi on the modes |k| <= KM:  delta J = p dphi + phi H dJ,  dv = V dJ"""
    H, V, _ = symbols(par, w, sig); B = -ph[:, None] * circc(H); B[np.arange(N), np.arange(N)] += 1
    J = sl.lu_solve(sl.lu_factor(B, overwrite_a=True, check_finite=False), p[:, None] * E, overwrite_b=True, check_finite=False)
    return (V[:, None] * np.fft.fft(J, axis=0) / N)[sel]
phM = np.fft.ifft(np.exp(2j * np.pi * k / n) * np.fft.fft(st[4])).real
sh = np.exp(2j * np.pi * k[sel] / n)
def kap(sig):
    return np.linalg.eigvals(sh[:, None] * (L(W.P[1], st[3], st[1], sig) @ L(W.P[0], st[0], phM, sig)))
def poles(par, ph):
    """exponents of one driven city: eigenvalues of the time map of its 3x3 linear system"""
    from scipy.integrate import solve_ivp
    A, F_, B, r, e, _ = par; c = np.fft.fft(ph) / N
    f = lambda t: (c @ np.exp(2j * np.pi * k * t / T)).real
    rhs = lambda t, y: (np.array([[-A - F_ * f(t), 0, B], [r * f(t), -r, 0], [0, e, -e]]) @ y.reshape(3, 3)).ravel()
    jac = lambda t, y: np.kron(np.array([[-A - F_ * f(t), 0, B], [r * f(t), -r, 0], [0, e, -e]]), np.eye(3))
    z = solve_ivp(rhs, (0, T), np.eye(3).ravel(), method="Radau", jac=jac, rtol=1e-8, atol=1e-12)
    return np.linalg.eigvals(z.y[:, -1].reshape(3, 3))
if __name__ == "__main__":
    print("grid", N, "T", T, " line Re sigma =", s0, " i.e. |mu| =", np.exp(s0 * T))
    pM, pC = poles(W.P[0], phM), poles(W.P[1], st[1])
    print("multipliers of one driven M:", pM, " of one driven C:", pC)
    np_ = sum(abs(np.concatenate([pM, pC])) > np.exp(s0 * T)); print("poles per pattern k right of the line:", np_)
    ka = kap(0.0); print("check: K(0) must have the eigenvalue 1 (time shift): distance", abs(ka - 1).min())
    im = np.linspace(2 * np.pi / T, 0, Q + 1); om = np.exp(-2j * np.pi * np.arange(n) / n)
    ph = []; mind = 1e9
    for y in im:
        ka = kap(s0 + 1j * y); g = 1 - om[:, None] * ka[None, :]; mind = min(mind, abs(g).min())
        ph.append(np.angle(np.prod(g / abs(g), axis=1)))
    ph = np.array(ph); d = (np.diff(ph, axis=0) + np.pi) % (2 * np.pi) - np.pi
    tot = d.sum() / (2 * np.pi)              # the end of the line for pattern k is the start for pattern k +- 1: only the sum closes
    print(f"largest phase step {abs(d).max():.3f}  closest eigenvalue to 1: {mind:.4f}  total winding {tot:.9f}")
    print("multipliers with |mu| > %.4f, all 300 patterns together: %d" % (np.exp(s0 * T), round(tot) + n * np_))
