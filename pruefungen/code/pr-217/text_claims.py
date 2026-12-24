"""Small checks of sentences in BERICHT.md and SATZ.md (floating point)."""
import numpy as np
from scipy.optimize import brentq
print('Theorem 2 read with the plain R = beta/gamma instead of rho = beta/(gamma + m):')
for T in (20, 52):
    d = 1/T
    def ok(R, k): m = d/k; r = R/(1 + m); mu = 1/k; return (r - 1 - mu)*abs(r - 1 - mu) - 1.1*mu*(r + mu)
    print(f'  immunity {T}: needed stay (in immunity durations)', {R: round(brentq(lambda k: ok(R, k), .3, 500), 2) for R in (1.5, 2, 3, 4, 4.5)},
          '| smallest R for stay = immunity:', round(brentq(lambda R: ok(R, 1), 2.5, 9), 3))
print('Examples rebuilt from the rounded table in SATZ.md (beta and stays as printed), equilibrium by Newton:')
ring = lambda m: np.array([[-m[i] if i == j else m[i] if j == (i - 1) % 3 else 0. for j in range(3)] for i in range(3)])
def line(a, b, e):                    # balanced; city 3 tiny. The split of the middle rate is not printed: 0.003/0.0031 taken from the program
    return np.array([[-a, a, 0], [b*30/61, -b, b*31/61], [0, e, -e]])
two = np.array([[-1., 1], [1, -1]])/400
for name, P, d, W, y in (('E1', two, .002, np.array([[1.137, 0], [23.4, 0]]), [46e-6, 790e-6]),
        ('E2', ring([1/48, 1, 1/156]), .002, np.diag([.050, 2.17, 1.08]), [47e-7, 820e-6, 220e-6]),
        ('E4', ring([1/31, 5, 1/112]), .002, np.diag([1.06, 8.65, 1.45]), [86e-6, 3700e-6, 810e-6]),
        ('E3', line(.0022, .0061, 6), 1e-4, np.diag([1.003, .31, 6.99]), [26e-8, 9e-8, 201e-7])):
    y = np.array(y); n = len(y); I = np.eye(n); K = np.linalg.inv(d*I - P)
    for _ in range(300):
        x = 1 - y - K@y; F = W@y; r = x*F - y + P@y
        s = np.linalg.solve(np.diag(x)@W - np.diag(F)@(I + K) - I + P, r); y = y - s*min(1, .5/max(1e-9, (s/y).max()))
    z = K@y; x = 1 - y - z; F = W@y; D = np.diag
    A = np.block([[P - D(F) - d*I, -D(x)@W - d*I], [D(F), D(x)@W - I + P]]); ev = np.linalg.eigvals(A)
    print(f'  {name}: residual {abs(x*F - y + P@y).max():.0e}, y* = {y}, rightmost', ev[np.argmax(ev.real)].round(7))
