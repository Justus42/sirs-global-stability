"""Exact check (sympy) of the identities (3), (4) and (5) in SATZ.md."""
import sympy as sp

al, ka, ga, de, mu, nu, xs, a, s, e, v = sp.symbols('alpha kappa gamma delta mu nu x a s e v', positive=True)
A, r, g = mu + nu + de, al + ka + mu, ga + mu
y, B, X0 = al * a / g, r * a, (mu + de) / A
T, G = (r + de + de * al / g) / A, 1 + (al + ka - nu) / g
h, M = (T + G) / 2 - 1, (T * G + 1) / 2 - (T + G) / 2 + 1
k = B / (2 * A * xs * a)
p = k * (r + de - A) / al
n = k / g * (2 * A * M * g ** 2 / al ** 2 - de * (r + de - A) / al)
U, Y = xs * (s - 1) + a * (e - 1), y * (v - 1)
dU, dY = -A * U + (A - r - de) * a * (e - 1) - de * Y, al * a * (e - 1) - g * Y
Sdot = (k * U + p * Y) * dU + (p * U + n * Y) * dY
t = xs / a
S, E, W = s - 1, e - 1, v - 1
R = t * S ** 2 / 2 + (E ** 2 / 2 + M * W ** 2 - (1 - h) * E * W) / t + h * S * W
print('(4) -S\' = B (sigma eps + R):', sp.simplify(Sdot + B * (S * E + R)) == 0)
R0 = X0 / xs
astar = A * (X0 - xs) / (r + de + de * al / g)
print('(5) x*/a* = T/(R0-1):', sp.simplify(xs / astar - T / (R0 - 1)) == 0)
gapc = de * (ka - nu) - (ga - nu) * (al + ka - nu)
print('(3) A g (G-T) = delta(kappa-nu) - (gamma-nu)(alpha+kappa-nu):', sp.simplify(A * g * (G - T) - gapc) == 0)
