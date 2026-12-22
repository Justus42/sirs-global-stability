"""Exact examples for the review: (B) holds for arbitrarily long immunity, the two examples of SATZ.md, corner cases."""
from fractions import Fraction as Q


def report(name, al, ka, ga, de, mu, nu):
    al, ka, ga, de, mu, nu = map(Q, (al, ka, ga, de, mu, nu))
    A, g = mu + nu + de, ga + mu
    T, G = (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g
    circle = (T - 2) ** 2 + (G - 2) ** 2
    B = nu <= al + ka and T <= G <= T + 2 and circle < 4
    gap1 = nu > ka and ka != ga
    gap2 = ka > ga and de * (ka - nu) >= (ga - nu) * (al + ka - nu)
    print(f'{name}: T = {float(T):.4f}, G = {float(G):.4f}, circle {float(circle):.4f}, (B) {B}, gap 1 {gap1}, gap 2 {gap2}')


report('SATZ.md, gap 2', '1/10', '1/5', '3/20', '3/10', 0, 0)
report('SATZ.md, gap 1', 1, 0, '1/5', '1/5', 0, '1/2')
for d in ('1/10', '1/1000', '1/1000000'):
    report(f'long immunity, gap 1, delta = {d}', 1, 0, '1/4', d, 0, '1/2')
for d in ('1/10', '1/1000', '1/1000000'):
    report(f'long immunity, gap 2, delta = {d}', 1, 1, '4/5', d, 0, '9/10')
report('T = G, R* = 0', 1, 0, 0, 1, 1, 0)
