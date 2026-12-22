"""Check of pull request 10: random systems that satisfy B or B0, V' at exact states."""
import random
from fractions import Fraction as Q

from pr010_exact import R, attack, condition_B, condition_B0, fractions3, system

rnd = random.Random(2026)


def rate():
    return Q(rnd.randint(1, 30), rnd.randint(1, 30))


def draw(near_rank_one):
    s = [fractions3(rnd, 1), fractions3(rnd, 1)]
    x, y, z = ([s[i][c] for i in R] for c in range(3))
    if near_rank_one:  # rank one with equal gamma, then every entry changed a little
        b, e = [rate(), rate()], Q(1, 10 ** rnd.randint(1, 4))
        W = [[y[i] / x[i] * b[j] * (1 + e * Q(rnd.randint(-9, 9), 9)) for j in R] for i in R]
    else:
        W = [[rate(), rate()], [rate(), rate()]]
    return system(W, x, y, z)


found = states = edge = 0
for _ in range(3000):
    D = draw(rnd.random() < .3)
    mu, eta = [Q(rnd.randint(-10, 70), 100) for _ in R], Q(rnd.randint(1, 60), 100)
    minors, corners = condition_B(D, mu, eta)
    if min(minors + corners) > 0:
        n, e, _ = attack(D, mu, rnd, 60)
        found, states, edge = found + 1, states + n, edge + e
print(f"B: {found} of 3000 systems, {states} states ({edge} with one city at y = 0), V' < 0 at all")

found = states = edge = 0
for _ in range(2500):
    D = draw(True)
    W = D["W"]
    slack, kappa = condition_B0(D)
    if slack > 0 and W[0][0] * W[1][1] != W[0][1] * W[1][0]:
        n, e, _ = attack(D, [kappa / c for c in D["I"]], rnd, 60)
        found, states, edge = found + 1, states + n, edge + e
print(f"B0, det W != 0: {found} of 2500 systems, {states} states ({edge} with one city at y = 0), V' < 0 at all")
