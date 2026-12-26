"""Second limit: rho -> infinity in limit.py (the free wave is much shorter than the immunity).
To leading order the free oscillation obeys w'' = 1 - exp(w); damping and season are both small
perturbations of the same size.  Energy balance over an orbit of frequency om0 locked k:1 to the
season gives a k T-periodic wave only if K >= K_k(E) = sum_j V_j^2 / (k om0 V_k), V_j = Fourier
amplitudes of w'.  The minimum over the energy E is the threshold for period k."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def orbit(hi, n=4096):
    """Orbit through w = hi > 0, w' = 0."""
    f = lambda t, y: [y[1], 1 - np.exp(y[0])]
    e = lambda t, y: y[1]
    e.direction, e.terminal = -1, True
    a = solve_ivp(f, (0, 1e-3), [hi, 0], rtol=1e-12, atol=1e-13, method="DOP853")
    s = solve_ivp(f, (0, 400), a.y[:, -1], events=e, rtol=1e-12, atol=1e-13, method="DOP853",
                  dense_output=True)
    P = s.t_events[0][0] + 1e-3
    t = np.arange(n) * P / n
    v = np.where(t < 1e-3, -t * (np.exp(hi) - 1), s.sol(np.maximum(t - 1e-3, 0))[1])
    return P, 2 * abs(np.fft.rfft(v)) / n


print("k   smallest K_k   at peak w   free period / linear period")
H = np.concatenate([[0.02, 0.05], np.linspace(0.1, 6, 119)])
D = [orbit(h) for h in H]
for k in range(1, 9):
    v = [np.sum(V[1:200] ** 2) / (k * 2 * np.pi / P * V[k]) for P, V in D]
    j = int(np.argmin(v))
    print(f"{k}   {v[j]:.4f}   {H[j]:.2f}   {D[j][0] / 2 / np.pi:.3f}")
