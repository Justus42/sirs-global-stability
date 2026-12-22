"""Exact check (sympy) of identity (2) in SATZ.md."""
import sympy as sp

al, ka, ga, de, mu, nu, xs, a, s, e, v = sp.symbols('alpha kappa gamma delta mu nu x a s e v', positive=True)
A, r, g = mu + nu + de, al + ka + mu, ga + mu
y, B, tau = al * a / g, r * a, xs / a
T, G = (r + de + de * al / g) / A, 1 + (al + ka - nu) / g
k = B / ((T + G) * A * xs * a)
p = k * (r + de - A) / al
n = k / g * (A * (T * G + 1) * g ** 2 / al ** 2 - de * (r + de - A) / al)
U, Y = xs * (s - 1) + a * (e - 1), y * (v - 1)
dU, dY = -A * U + (A - r - de) * a * (e - 1) - de * Y, al * a * (e - 1) - g * Y
Sdot = (k * U + p * Y) * dU + (p * U + n * Y) * dY
Q = ((tau * (s - 1) + e - v) ** 2 + T * G * (v - 1) ** 2) / (tau * (T + G))
print('(2) -S\' = B (sigma v_hat + Q):', sp.simplify(Sdot + B * ((s - 1) * (v - 1) + Q)) == 0)
w = v / e - 1
E1 = (1 - 1 / e) * (s * v - e) + (1 - 1 / v) * (e - v)
print('(1) case q = 1:', sp.simplify(E1 - (s - 1) * (v - 1) + w * (s - 1) + w ** 2 / (1 + w)) == 0)
