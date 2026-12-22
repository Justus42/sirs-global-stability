"""Exact sign of V' for SATZ.md (section 3), independent code.

usage: python3 vdot_exact.py {ok|K|no_new|half|kappa|nosat} [networks] [seed]

V' contains no logarithm, so for rational data its sign is decided exactly with fractions.  It is formed from the gradient of V
and the model of section 2; formulas (1) and (2) are not used.  The weights t, w, kappa are rational because the equilibrium and
t are chosen first and the rates follow.
  ok      assumption 2, cities of all kinds mixed: I, IIa, IIb, IIc, closed with nu < gamma, closed with nu >= gamma
  K       open cities, only (K) instead of assumption 2
Controls, V' > 0 must appear:
  no_new  without the new term w G(x+y+tz)      half  new weight halved      kappa  weight kappa doubled
  nosat   g(y) = y^2/y* instead of an admissible saturation"""
import random
import sys
from collections import Counter
from fractions import Fraction as F

mode = sys.argv[1]
nets = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
R = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
STRICT = mode != 'K'


def rq(spread=1.5):
    return F(max(1, round(1000 * 2.718281828 ** R.gauss(0, spread))), 1000)


def finish(kind, ga, de, nu, mS, mI, mR, X, Y, Z, t, w, k):
    return dict(kind=kind, g=ga, d=de, nu=nu, mS=mS, r=ga + mI, e=de + mR, X=X, Y=Y, Z=Z, t=t, w=w, k=k)


def admissible(ga, de, nu, mS, mI, mR):
    if min(mS, mI, mR) <= 0:
        return False
    if STRICT:
        return mS <= mI and mS <= mR and (nu <= ga or mR <= mI)
    return True


def equilibrium(ga, de, nu, mS, mI, mR):
    """random equilibrium on the line x' + y' = 0, z' = 0"""
    r, e, a = ga + mI, de + mR, mS + nu
    X = F(R.randint(1, 999), 1000) * mS * e / (a * e - de * nu)
    Y = (mS * e - (a * e - de * nu) * X) / (e * r - de * ga)
    return X, Y, (ga * Y + nu * X) / e


def case_I():
    while True:
        ga, de, t, mI = rq(), rq(), rq(.7), rq()
        nu = ga + rq() * R.choice([0, 1, 1])
        r = ga + mI
        e = de / t + r - t * ga                                # f(t) = 0
        mR, mS = e - de, rq()
        if R.random() < .5 and mR > 0:                         # also muS close to the bound
            mS = min(mI, mR) * F(R.randint(1, 1000), 1000)
        if not admissible(ga, de, nu, mS, mI, mR):
            continue
        if (ga - nu) * t > ga - nu + mI - mS:                  # (K)
            assert not STRICT, 'assumption 2 does not give (K)'
            continue
        X, Y, Z = equilibrium(ga, de, nu, mS, mI, mR)
        return finish('I', ga, de, nu, mS, mI, mR, X, Y, Z, t, de * ga / (e * r - de * ga), de / (e + t * ga))


def case_II():
    while True:
        ga, de = rq(), rq()
        nu = ga * F(R.randint(0, 999), 1000) * R.choice([0, 1, 1, 1])
        mS = rq()
        if STRICT:
            mI, mR = mS + rq() * R.choice([0, 1]), mS + rq() * R.choice([0, 1])
        else:
            mI, mR = rq(), rq()
        r, e, a = ga + mI, de + mR, mS + nu
        c = (r - a) / (ga - nu)
        rho = lambda t: r - t * ga
        f = lambda t: t * e - de - t * rho(t)
        if c <= 0 or f(c) < 0:
            assert not STRICT, 'assumption 2 does not give (K)'
            continue
        X, Y, Z = equilibrium(ga, de, nu, mS, mI, mR)
        H = f(c) * Z - (1 - nu / ga) * rho(c) * X
        P = X + Y + c * Z
        if H >= 0:
            return case_IIa()
        if f(c) > 0:
            return finish('IIb', ga, de, nu, mS, mI, mR, X, Y, Z, c, (1 - nu / ga) * X * de / (P * f(c)), de * Z / (ga * P))
        return finish('IIc', ga, de, nu, mS, mI, mR, X, Y, Z, c, (1 + 2 * P / (c * Z)) * de * Z / (rho(c) * P), de * Z / (ga * P))


def case_IIa():
    """t, x*, z* first, e from H(t) = 0, muS from x' + y' = 0 (this fixes the scale of x*, y*, z* automatically)"""
    while True:
        ga, de, r_, t = rq(), rq(), rq(), rq(.7)
        nu = ga * F(R.randint(0, 999), 1000) * R.choice([0, 1, 1, 1])
        X, Z = F(R.randint(1, 999), 1000), rq()
        r = ga + r_
        rho = r - t * ga
        if rho <= 0:
            continue
        e = (de + t * rho + (1 - nu / ga) * rho * X / Z) / t
        Y = (e * Z - nu * X) / ga
        if Y <= 0:
            continue
        mS = (nu * X - de * Z + r * Y) / (1 - X)
        mI, mR = r_, e - de
        if not admissible(ga, de, nu, mS, mI, mR) or t * (ga - nu) > r - mS - nu:       # t <= c
            continue
        P = X + Y + t * Z
        return finish('IIa', ga, de, nu, mS, mI, mR, X, Y, Z, t, de * Z / (rho * P), de * Z / (ga * P))


def case_closed():
    ga, de, nu = rq(), rq(), rq() * R.choice([0, 1, 1, 1])
    X = F(R.randint(1, 999), 1000) * de / (de + nu)
    Y = (1 - X * (de + nu) / de) * de / (de + ga)
    Z = 1 - X - Y
    k = de / (de + ga) if nu >= ga else de * Z / ga
    return finish('closed+' if nu >= ga else 'closed-', ga, de, nu, F(0), F(0), F(0), X, Y, Z, F(1), F(1), k)


def balance(b):
    """c > 0 with c_i b_ij having equal row and column sums"""
    n = len(b)
    A = [[b[j][i] - (sum(b[i]) if i == j else 0) for j in range(n)] for i in range(n)]
    A[-1] = [F(1)] * n
    rhs = [F(0)] * (n - 1) + [F(1)]
    for i in range(n):
        p = next(k for k in range(i, n) if A[k][i])
        A[i], A[p], rhs[i], rhs[p] = A[p], A[i], rhs[p], rhs[i]
        for k in range(n):
            if k != i and A[k][i]:
                q = A[k][i] / A[i][i]
                A[k] = [u - q * v for u, v in zip(A[k], A[i])]
                rhs[k] -= q * rhs[i]
    c = [rhs[i] / A[i][i] for i in range(n)]
    assert min(c) > 0
    return c


def saturation(Yj):
    if mode == 'nosat':
        return lambda y: y * y / Yj
    kind, c = R.randrange(4), rq() / Yj
    if kind == 0:
        return lambda y: y
    if kind == 1:
        return lambda y: y / (1 + c * y)
    if kind == 2:
        return lambda y: min(y, 1 / c)                          # plateau, kink
    s = F(R.randint(0, 9), 10)
    return lambda y: y if y <= 1 / c else 1 / c + s * (y - 1 / c)


def state(cities, near):
    out = []
    for q in cities:
        f = []
        for _ in range(3):
            m = R.random()
            if near:
                f.append(1 + F(R.randint(-1000, 1000), 1000 * near))
            elif m < .1:
                f.append(F(1, 10 ** R.randint(3, 9)))
            elif m < .2:
                f.append(F(10 ** R.randint(1, 5)))
            else:
                f.append(rq(R.choice([.3, 1, 2])))
        s = [f[0] * q['X'], f[1] * q['Y'], f[2] * q['Z']]
        if q['kind'].startswith('closed'):
            T = sum(s)
            s = [v / T for v in s]
        out.append(s)
    return out


stats, bad, states, equal = Counter(), 0, 0, 0
for _ in range(nets):
    n = R.randint(1, 4)
    gens = [case_I, case_II, case_IIa] + ([case_closed, case_closed] if STRICT else [])
    cs = [R.choice(gens)() for _ in range(n)]
    stats.update(q['kind'] for q in cs)
    g = [saturation(q['Y']) for q in cs]
    W = [[rq() if (j == (i + 1) % n or R.random() < .5) else F(0) for j in range(n)] for i in range(n)]
    for i, q in enumerate(cs):
        s = sum(W[i][j] * g[j](cs[j]['Y']) for j in range(n))
        W[i] = [v * q['r'] * q['Y'] / (q['X'] * s) for v in W[i]]
    c = balance([[cs[i]['X'] * W[i][j] * g[j](cs[j]['Y']) for j in range(n)] for i in range(n)])
    hit = False
    for trial in range(13):
        near = [0] * 9 + [10, 1000, 10 ** 6, 10 ** 12]
        st = state(cs, near[trial]) if trial else [[q['X'], q['Y'], q['Z']] for q in cs]
        tot, still = F(0), True
        for i, q in enumerate(cs):
            x, y, z = st[i]
            J = x * sum(W[i][j] * g[j](st[j][1]) for j in range(n))
            dx = q['mS'] * (1 - x) - q['nu'] * x + q['d'] * z - J
            dy = J - q['r'] * y
            dz = q['g'] * y + q['nu'] * x - q['e'] * z
            if trial == 0:
                assert dx == dy == dz == 0
            P, Ps = x + y + q['t'] * z, q['X'] + q['Y'] + q['t'] * q['Z']
            w, k = q['w'], q['k']
            w *= {'no_new': 0, 'half': F(1, 2)}.get(mode, 1)
            k *= {'kappa': 2}.get(mode, 1)
            tot += c[i] * ((1 - q['X'] / x) * dx + (1 - q['Y'] / y) * dy + w * (1 - Ps / P) * (dx + dy + q['t'] * dz)
                           + k * (1 - q['Z'] / z) * dz)
            still &= (x, y, z) == (q['X'], q['Y'], q['Z'])
        states += 1
        if tot > 0 or (tot == 0 and not still):
            hit = True
    bad += hit
print(f"{mode}: {nets} networks, {states} states, networks with V' > 0 (or V' = 0 off equilibrium): {bad}; cities {dict(sorted(stats.items()))}")
