"""One city for which NO function V(x,y,z) satisfies V' <= J* (h(phi) - h(v)) for every input phi.
A periodic input phi (two levels) is applied. If the mean of h(phi) is below the mean of h(v), such a V cannot exist.
Two methods: matrix exponentials with Gauss quadrature, and a Runge-Kutta run over many periods. Floating point, a hint."""
import sys
import numpy as np
from scipy.linalg import expm
from scipy.integrate import solve_ivp

ms, mi, mr, g, d, nu, X = .01, 1e-5, 1e-5, 1., 1., 0., .2        # muS is 1000 times muI = muR
r, a, e = g + mi, ms + nu, d + mr; M = a * e - d * nu
x0 = ms * e / M; Y = (x0 - X) * M / (r * e - g * d); Fs = r * Y / X
h = lambda q: q - 1 - np.log(q)
node, wt = np.polynomial.legendre.leggauss(12)


def means(levels, Ts):
    P = np.eye(4); seg = []
    for f, T in zip(levels, Ts):
        A = np.array([[-a - Fs * f, 0, d, ms], [Fs * f, -r, 0, 0], [nu, g, -e, 0], [0, 0, 0, 0]]); seg.append((f, A, T)); P = expm(A * T) @ P
    s = np.r_[np.linalg.solve(np.eye(3) - P[:3, :3], P[:3, 3]), 1]; s0 = s.copy(); hv = hf = 0
    for f, A, T in seg:
        ed = np.r_[0, np.geomspace(1e-3, T, 60)]
        for l, u in zip(ed[:-1], ed[1:]):
            for q, w in zip(node, wt): hv += w * (u - l) / 2 * h((expm(A * ((u + l) / 2 + q * (u - l) / 2)) @ s)[1] / Y)
        s = expm(A * T) @ s; hf += T * h(f)
    return hf / sum(Ts), hv / sum(Ts), s0


print(f'equilibrium x* = {X}, y* = {Y:.4f}, F* = {Fs:.3f}')
levels, Ts = (1., .001), (float(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (50., 10.)
hf, hv, s0 = means(levels, Ts)
print(f'input phi = {levels[0]} for {Ts[0]} time units, then {levels[1]} for {Ts[1]}, repeated')
print(f'exponentials: mean h(phi) = {hf:.6f}, mean h(v) = {hv:.6f}, difference {hf - hv:.6f}')
f = lambda f_: (lambda t, s: [ms - a * s[0] + d * s[2] - s[0] * Fs * f_, s[0] * Fs * f_ - r * s[1], g * s[1] + nu * s[0] - e * s[2], h(s[1] / Y)])
s = np.r_[s0[:3] * 1.0, 0]
for k in range(5):
    s[3] = 0
    for q, T in zip(levels, Ts): s = solve_ivp(f(q), (0, T), s, method='DOP853', rtol=1e-11, atol=1e-13).y[:, -1]
print(f'Runge-Kutta: mean h(v) = {s[3] / sum(Ts):.6f}, return error {np.abs(s[:3] - s0[:3]).max():.1e}')
c1, c2, _ = means((2., .5), (50., 50.))
print(f'control, phi around the equilibrium (2, 0.5): difference must be positive: {c1 - c2:.6f}')
