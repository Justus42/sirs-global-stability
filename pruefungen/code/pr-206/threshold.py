"""Exact control: same matrices and x, other T. The Routh count must switch from 0 to 2."""
from exact import EX, F, charpoly, fr, jac_full, routh
for k, Ts in (('D', (10, 66, 67, 1000)), ('C', (100, 429, 430, 5000))):
    e = EX[k]; x, u, v = ([F(a) for a in e[c]] for c in 'xuv')
    for T in Ts:
        s = (1+e['T'])/(1+T)
        J = jac_full(fr(e['W']), fr(e['M']), F(1, T), x, [a*s for a in u], [a*s for a in v])
        print(k, 'T =', T, 'roots with positive real part:', routh(charpoly(J))[0])
