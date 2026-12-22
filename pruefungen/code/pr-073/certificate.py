"""One instance of the theorem certified in exact rational arithmetic (no floating point in the final test).

For the two examples of SATZ.md section 3 (rates per day) a rational P is given and the 3x3 matrix of
d/dt(zeta' P zeta) + B Phi is shown to be negative definite by Sylvester's criterion. P is guessed in floating point.
"""
from fractions import Fraction as Fr

import numpy as np
import sympy as sp


def certify(rates, q, Tscale):
    al, ka, ga, de, mu, nu = map(sp.Rational, rates)
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    xs = sp.Rational(1, 3) * (mu + de) / A                 # R0 = 3
    a = (mu + de - A * xs) / (de * (1 + al / g) + r)
    y = al * a / g
    T = sp.Rational(Tscale) * xs / a
    s, e, v = sp.Matrix([1, 0, -1]) / xs, sp.Matrix([0, 0, 1]) / a, sp.Matrix([0, 1, 0]) / y
    F = (s * e.T + e * s.T) / 2 + sp.Rational(q) * (T * s * s.T + (e * e.T + v * v.T) / T) / 2
    M, N = sp.Matrix([[-A, -de], [0, -g]]), sp.Matrix([A - r - de, al])
    # floating point guess: stabilising solution of the Riccati equation through the Hamiltonian matrix
    f = lambda X: np.array(X.tolist(), float)
    Q0, S0, R0 = f(F[:2, :2]), f(F[:2, 2:]), float(F[2, 2])
    m, n = f(M), f(N)
    sc = 1e-4 * abs(R0)
    Q0, R0 = Q0 + sc * np.eye(2), R0 + sc
    Ac = m - n @ S0.T / R0
    Ham = np.block([[Ac, -n @ n.T / R0], [-(Q0 - S0 @ S0.T / R0), -Ac.T]])
    lam, U = np.linalg.eig(Ham)
    U = U[:, lam.real < 0]
    assert U.shape[1] == 2
    P = np.real(U[2:] @ np.linalg.inv(U[:2]))
    P = (P + P.T) / 2
    P = sp.Matrix(2, 2, [sp.Rational(Fr(float(z)).limit_denominator(10 ** 6)) for z in P.flat])
    G = sp.zeros(3)
    G[:2, :2], G[:2, 2:], G[2:, :2] = M.T * P + P * M, P * N, (P * N).T
    G = -(G + F)
    ok = all(G[:k, :k].det() > 0 for k in (1, 2, 3)) and P[0, 0] > 0 and P.det() > 0
    print('rates', rates, 'q', q, 't', Tscale, 'P', P.tolist(), 'certified' if ok else 'NOT certified')
    return ok


gap1, gap2 = ('1/5', '1/200', '3/20', '1/180', '0', '1/100'), ('1/5', '1/5', '1/20', '1/180', '0', '0')


def bound(rates):
    """largest q allowed by (F) and the matching t (floating point)"""
    al, ka, ga, de, mu, nu = (float(sp.Rational(z)) for z in rates)
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    l = 1j * np.r_[0, np.logspace(-6, 5, 20000)]
    H, L = (l + r + de + de * al / (l + g)) / (l + A), np.abs(g / (l + g)) ** 2
    best = max((np.min(H.real / (t * abs(H) ** 2 / 2 + (1 + L) / (2 * t))), t) for t in np.logspace(-3, 1, 800))
    return best


if __name__ == '__main__':
    for rates, qs in ((gap1, '7/20'), (gap2, '4/25')):
        qmax, t = bound(rates)
        print('bound', round(qmax, 4), 't', round(t, 4))
        assert certify(rates, qs, str(Fr(t).limit_denominator(1000)))
