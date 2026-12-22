"""Exact checks of remarks around the theorem."""
from fractions import Fraction as Fr


def TG(al, ka, ga, de, mu, nu):
    A, g = mu + nu + de, ga + mu
    return (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g


print('limit 1+T/(T+G) as delta = mu -> 0, nu = kappa = 0, alpha = 1')
for ga in (Fr(1), Fr(0)):
    print('  gamma =', ga, [float(1 + T / (T + G)) for T, G in (TG(Fr(1), 0, ga, Fr(1, n), Fr(1, n), 0) for n in (10, 1000, 100000))])
print('beta_I = 0, a(0) = 0 < y(0): a\' = a (beta_A x - r) = 0, so a = 0 for all t although R0 > 1')
