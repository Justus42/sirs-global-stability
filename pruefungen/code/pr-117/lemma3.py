"""Lemma 3 with everything free that its proof leaves free: H from (4) minimised over
e, v > 0, a*, chi in [0,1], delta >= 8, eta with eta(1+delta) >= 1, eta <= 0.13, eta e <= M, eta v <= M, -1 < u <= P <= 2/5.
Random starts and hill climbing, floating point.  Control: P up to 40."""
import math, random, sys, time
rnd = random.Random(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); top = .4 if len(sys.argv) < 4 else 40.
def H(p):
    le, lr, a, chi, ld, th, lP, us, neg = p
    try:
        e = math.exp(le); rho = math.exp(lr); v = rho * e; a = 1 / (1 + math.exp(-a)); chi = 1 / (1 + math.exp(-chi)); de = 8 + math.exp(ld)
        P = top / (1 + math.exp(-lP)); U = 1 / (1 + math.exp(-us)); u = -U if neg else P * U
        M = a * e + (1 - a) * v; F = chi * e + (1 - chi) * v - 1
        lo, hi = 1 / (1 + de), min(.13, M / e, M / v)
        if lo > hi: return None
        eta = lo + (hi - lo) / (1 + math.exp(-th)); D = -(1 + de) * u / P - de * (M - 1); w = rho - 1
        t = (u * w, w * w / rho, -u * F, v * u * u, eta * P * D * D, -eta * P * D * F)
        dist = u * u + w * w / (1 + rho) + (e - 1) ** 2 / (1 + e)
        return (sum(t) / dist, sum(t) / sum(map(abs, t))) if dist > 1e-9 else None
    except (OverflowError, ZeroDivisionError): return None
n = bad = 0; best = (9, 9)
while time.time() < end:
    p = [rnd.gauss(0, 2), rnd.gauss(0, 2), rnd.gauss(0, 3), rnd.gauss(0, 3), rnd.gauss(2, 3), rnd.gauss(0, 4), rnd.gauss(0, 4), rnd.gauss(0, 4), rnd.random() < .5]
    c = H(p)
    if c is None: continue
    n += 1; s = 1.
    for k in range(1500):
        q = [x + rnd.gauss(0, s) * (rnd.random() < .4) for x in p[:-1]] + p[-1:]
        h = H(q)
        if h and h[0] < c[0]: p, c = q, h
        elif k % 150 == 149: s *= .4
    if c[1] < -1e-9: bad += 1
    if c[0] < best[0]: best = c
print(f'P <= {top}: {n} climbs, H < 0 in {bad}, smallest H/dist^2 {best[0]:.2e}, H/size there {best[1]:.2e}')
