"""SATZ.md sections 2 and 3 with exact fractions: Lemma 1 as a change of units of the raw equations, signs, (M), (I1), (I2+). usage: lemma1.py"""
import random
from fractions import Fraction as Q
random.seed(7); r = lambda: Q(random.randint(1, 60), random.randint(1, 60)); z0 = lambda v: v if random.random() < .7 else Q(0)
def field(s, J, L, p, R): x, a, y, z = s; mu, nu, ka, al, ga, de, da, dy, eta = R; return [L*(1-p)-(mu+nu)*x+de*z-J, J-(mu+al+ka+da)*a, al*a-(mu+ga+dy)*y, L*p+ka*a+ga*y+nu*x-(mu+de+eta)*z]
cnt = dict(M=0, notM=0, simple=0); bad = 0; ctl = 0
while cnt['M'] < 4000:
    mu, ka, al, ga, de, da, dy, eta = r(), z0(r()), r(), r(), r(), z0(r()), z0(r()), r()
    f = eta*Q(random.randint(1, 99), 100); nu = f*(de+eta-f)/(eta-f)                     # then f is a zero of D(-q); it is the smaller one:
    f2 = de+eta+nu-f; bad += not (f*f2 == eta*nu and f < f2 and f < nu and f < eta)
    rh, ro, eh = al+ka+da, ga+dy, de+eta; N = lambda q: (eh-q)*(rh-q)*(ro-q)-de*ka*(ro-q)-de*al*ga
    M = f < ro and N(f) >= 0
    # (M) by its definition f1 <= l1: N(-q) must be positive on a grid of [0, f1)
    grid = all(N(f*k/40) > 0 for k in range(40)); bad += M and not grid
    if eta <= da and eta <= dy: cnt['simple'] += 1; bad += not M
    d1 = de+eta-f; k1 = ka*de/d1; a1 = rh-f-k1
    if not M: cnt['notM'] += 1; ctl += a1 <= 0 or ro-f-de*al*ga/(d1*a1) < 0; continue
    cnt['M'] += 1; g1 = de*al*ga/(d1*a1); y1 = ro-f-g1; new = (mu+f, nu-f, k1, a1, g1, d1, Q(0), y1, Q(0)); bad += min(new) < 0 or min(new[1], d1, a1, g1) <= 0
    s = [r() for _ in range(4)]; J, L, p = r(), r(), Q(random.randint(0, 10), 10); c = (1, 1, a1/al, de/d1)
    old = field(s, J, L, p, (mu, nu, ka, al, ga, de, da, dy, eta)); L2 = L*(1-p)+L*p*de/d1; p2 = 1-L*(1-p)/L2; bad += not 0 <= p2 <= 1
    bad += [ci*o for ci, o in zip(c, old)] != field([ci*v for ci, v in zip(c, s)], J, L2, p2, new)
    I1 = lambda ka, al, ga, de, da, dy: ka*(al+ka+da) <= ka*(ga+dy)+al*ga; I2 = lambda ka, al, ga, de, da, dy: ka*de <= ka*(ga+dy)+al*ga
    bad += I1(ka, al, ga, de, da, dy) != I1(*new[2:8]); bad += (ka*(de+eta-ro) <= al*ga) != I2(*new[2:8])
print(cnt, '; violations:', bad, '; control: outside (M) a new rate is negative (or alpha~ <= 0) in', ctl, 'of', cnt['notM'])
