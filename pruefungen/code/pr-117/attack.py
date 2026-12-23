"""Search for a violation: maximise E0 and E1 (floating point) over rates AND states together, by hill climbing.
Functions V from functions.py; the derivative comes from the reduced model.  A hint, not a proof.
Usage: python3 attack.py SEED SECONDS [control]"""
import math, random, sys, time
from collections import Counter
from fractions import Fraction

from functions import case


class Exact:            # same calculation in rational numbers; roots and exponentials are rounded once, then squared back
    exp = staticmethod(lambda x: Fraction(math.exp(x)))
    sqrt = staticmethod(lambda x: Fraction(math.sqrt(x)))

rnd = random.Random(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); control = len(sys.argv) > 3
want = ['I disc', 'I psi=0', 'II beta', 'II disc', 'III beta', 'corner beta', 'corner small']


def value(p, stage, L=math):
    """p = logs: r-1, kappa (logit), delta, nu param, P, s share, rho, M share"""
    try:
        r = 1 + L.exp(p[0]); ka = 1 / (1 + L.exp(-p[1])) if p[1] > -12 else 0 * L.exp(0)
        if ka > 1 - 1e-9: return None
        ga = (r - ka) / (r - 1); al = r - ka; de = L.exp(p[2]); nu = ka + L.exp(p[3]); P = L.exp(p[4])
        w = L.sqrt(nu); nu = w * w
        res = case(al, ka, ga, de, nu, P, w)
        if res is None: return None
        name, psi, S0, S1, ell = res
        s = (1 + P) / (1 + L.exp(-p[5])); g = L.sqrt(s); s = g * g; rho = L.exp(p[6])
        T = (1 + nu * ell) / de + 1 + ell - ell * s
        if T <= 0: return None
        M = T / (1 + L.exp(-p[7])); m = al + ga
        e = M / (ga / m + al / m * rho); v = rho * e; u = s - 1
        xh, ah, yh = ell * u, ga / m * (e - 1), al / m * (v - 1); zh = -xh - ah - yh
        dz = ka * ah + ga * yh + nu * xh - de * zh; dy = al * ah - ga * yh
        ps = psi(g); Y = 1 + de * zh - nu * xh
        S = (S1 if stage else S0)(zh, yh, dz, dy)
        if control: S = S / 2
        if stage: t = [v * (u - s * ps), 2, -s * rho, -1 / rho, ps * Y, S]
        else: t = [e * (u - s * ps), -u, ps * Y, S]
        E, size = sum(t), sum(map(abs, t))
        dist = u * u / (1 + abs(u)) + (e - 1) ** 2 / (1 + e) + (v - 1) ** 2 / (1 + v)
        if dist < 1e-10: return None
        return name, E / dist, E / size
    except (OverflowError, ZeroDivisionError, AssertionError):
        return None


cnt, best = Counter(), {}
while time.time() < end:
    stage = rnd.randint(0, 1)
    p = [rnd.uniform(-5, 6), rnd.uniform(-14, 8), rnd.uniform(-7, 9), rnd.uniform(-7, 9), rnd.uniform(-7, 9),
         rnd.uniform(-9, 9), rnd.uniform(-7, 7), rnd.uniform(-9, 9)]
    if rnd.random() < .5:       # corner region
        ka = 1 / (1 + math.exp(-p[1])); r = 1 + math.exp(p[0]); m = r * (r - ka) / (r - 1); B = 1 - ka
        p[2] = math.log((m + ka) ** 2 / B) + rnd.expovariate(1); p[3] = 2 * math.log(2 * m / B) + rnd.expovariate(1)
        p[4] = rnd.uniform(-7, 1)
    elif rnd.random() < .3:     # nu slightly above 1, delta of order Sigma: disc function of 4.1
        ka = rnd.choice([0, .3 * rnd.random()]); p[1] = -13 if ka == 0 else math.log(ka / (1 - ka))
        p[0] = rnd.uniform(-1, 1.5); r = 1 + math.exp(p[0]); m = r * (r - ka) / (r - 1)
        p[3] = math.log(1 - ka + 10 ** rnd.uniform(-3, 0)); p[2] = math.log(m) + rnd.uniform(-3, .3); p[4] = rnd.uniform(1.8, 9)
    cur = value(p, stage)
    if cur is None: continue
    name = cur[0]; st = rnd.choice([.03, .3, 1])
    for k in range(400):
        q = [x + rnd.gauss(0, st) * (rnd.random() < .5) for x in p]
        new = value(q, stage)
        if new and new[0] == name and new[1] > cur[1]: p, cur = q, new
        elif k % 80 == 79: st *= .4
    key = (name, 'E%d' % stage); cnt[key] += 1
    if cur[2] > 1e-9:               # decide suspects in exact rational arithmetic
        hp = value(p, stage, Exact)
        cnt[key + ('suspect',)] += 1
        if hp and hp[1] > 0: cnt[key + ('VIOLATED',)] += 1
        if hp: cur = (hp[0], float(hp[1]), float(hp[2]))
    if key not in best or cur[2] > best[key][0]: best[key] = (cur[2], cur[1], p)
for k in sorted(cnt):
    print(*k, cnt[k], '' if len(k) > 2 else 'largest E/size %.2e, E/dist^2 %.2e' % best[k][:2])
