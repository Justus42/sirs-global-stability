"""Check of PR 52, Theorem 1: sign of V' in exact rational arithmetic, straight from the vector field.

Cities: type A, type I (two stages, kappa <= gamma) and type II with one severity (random stage graph).
All summands of V' are rational because d/dt[q - q* - q* ln(q/q*)] = (1 - q*/q) q'.
g is drawn from rational families that satisfy (S): identity, y/(1+cy), min(y,c), and a star-shaped
g that is NOT concave (rise, plateau, rise along a ray).  Optional outer saturation G_i.
Modes: ok | square (g = y^2) | dome (g = y(c-y): concave, g(0)=0, positive on (0,1], but not increasing) | kappa (kappa > gamma)
  python3 satz1_exact.py
"""
import random
from fractions import Fraction as Q

R = random.Random(52)


def rat(lo=-2, hi=2):
    return Q(max(1, round(10 ** R.uniform(lo, hi) * 1000)), 1000)


def solve(A, b):
    n = len(A)
    M = [list(r) + [b[i]] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        M[c] = [t / d for t in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [s - f * t for s, t in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]


def make_g(mode):
    if mode == "square":
        return lambda y: y * y
    if mode == "dome":
        c = 1 + Q(R.randint(1, 30), 100)
        return lambda y: y * (c - y)
    k, c = R.randrange(5), rat(-1, 3)
    if k == 0:
        return lambda y: y
    if k == 1:
        return lambda y: y / (1 + c * y)
    if k == 2:
        return lambda y: min(y, 1 / (1 + c))
    if k == 3:                                   # y, then flat, then along the ray (a/b) y: (S) but not concave
        a = Q(R.randint(1, 40), 100)
        b = a + Q(R.randint(1, 40), 100)
        return lambda y: y if y <= a else (a if y <= b else a / b * y)
    return lambda y: y / (1 + c * y) + min(y, 1 / (1 + c))


class City:
    def __init__(s, mode):
        s.ty = "I" if mode == "kappa" else R.choice(["A", "I", "II"])
        s.mu, s.de = R.choice([Q(0), rat()]), rat()
        if s.ty == "A":
            s.b, s.t, s.rho = [Q(1)], [[Q(0)]], [rat()]
        elif s.ty == "I":
            ga = rat()
            ka = ga * (1 + rat(0, 2)) if mode == "kappa" else ga * R.choice([Q(0), Q(1), Q(R.randint(1, 99), 100)])
            s.b, s.t, s.rho = [Q(1), Q(0)], [[Q(0), rat()], [Q(0), Q(0)]], [ka, ga]
        else:
            K = R.randint(2, 3)
            w = [Q(R.randint(1, 9)) for _ in range(K)]
            s.b = [t / sum(w) for t in w]
            s.t = [[rat() if p != q and R.random() < .5 else Q(0) for q in range(K)] for p in range(K)]
            s.rho = [rat()] * K
        K = s.K = len(s.b)
        s.R = [s.rho[q] + s.mu + sum(s.t[q]) for q in range(K)]
        s.k = solve([[(s.R[q] if p == q else 0) - s.t[p][q] for p in range(K)] for q in range(K)], s.b)
        s.zk = sum(r * k for r, k in zip(s.rho, s.k)) / (s.de + s.mu)
        s.T = sum(s.k) + s.zk


def random_state(eq):
    if R.random() < .35:                                   # near the equilibrium
        e = 10 ** R.uniform(-3, -.3)
        v = [q * Q(round((1 + e * R.uniform(-1, 1)) * 10 ** 6), 10 ** 6) for q in eq]
    else:                                                  # anywhere, also extremely close to the boundary
        v = [Q(max(1, round(10 ** (-R.uniform(0, R.choice([1, 3, 8])) + 9))), 10 ** 9) for _ in eq]
    t = sum(v)
    return [q / t for q in v]


def network(mode):
    n = R.randint(1, 3)
    C = [City(mode) for _ in range(n)]
    idx = [(j, q) for j in range(n) for q in range(C[j].K)]
    W = [[rat() if R.random() < .5 else Q(0) for _ in idx] for _ in range(n)]
    for i in range(n):
        cand = [a for a, (j, q) in enumerate(idx) if j == (i + 1) % n]
        a = R.choice(cand)
        W[i][a] = W[i][a] or rat()
    g = [[make_g(mode) for _ in idx] for _ in range(n)]
    co = [R.choice([Q(0), rat()]) if mode in ("ok", "kappa") else Q(0) for _ in range(n)]
    J = [Q(R.randint(1, 99), 100) / c.T for c in C]
    X = [1 - c.T * j for c, j in zip(C, J)]
    I = [C[j].k[q] * J[j] for j, q in idx]
    # scale the rows so that the inner sum is s0 and the outer factor gives F* = J*/x*
    kap = []
    for i in range(n):
        tot = sum(W[i][a] * g[i][a](I[a]) for a in range(len(idx)))
        s0 = rat(-1, 1)
        W[i] = [w * s0 / tot for w in W[i]]
        kap.append(J[i] / X[i] / (s0 / (1 + co[i] * s0)))
    share = [[W[i][a] * g[i][a](I[a]) for a in range(len(idx))] for i in range(n)]
    share = [[t / sum(r) for t in r] for r in share]
    A = [[sum(share[i][a] for a, (jj, q) in enumerate(idx) if jj == j) for j in range(n)] for i in range(n)]
    # B = c J* solves B A = B
    M = [[(A[i][j] - (1 if i == j else 0)) for i in range(n)] for j in range(n)]
    M[-1] = [Q(1)] * n
    B = solve(M, [Q(0)] * (n - 1) + [Q(1)])
    assert min(B) > 0
    Qa = [sum(B[i] * share[i][a] for i in range(n)) for a in range(len(idx))]
    return n, C, idx, W, g, co, kap, J, X, I, B, Qa


def vdot(net, S):
    n, C, idx, W, g, co, kap, J, X, I, B, Qa = net
    tot = Q(0)
    for i, c in enumerate(C):
        K, st = c.K, S[i]
        x, Is, z = st[0], st[1:-1], st[-1]
        inner = sum(W[i][a] * g[i][a](S[j][1 + q]) for a, (j, q) in enumerate(idx) if W[i][a])
        inc = x * kap[i] * inner / (1 + co[i] * inner)
        dx = c.mu * (1 - x) + c.de * z - inc
        dI = [c.b[q] * inc + sum(c.t[p][q] * Is[p] for p in range(K)) - c.R[q] * Is[q] for q in range(K)]
        dz = sum(r * y for r, y in zip(c.rho, Is)) - (c.de + c.mu) * z
        assert dx + sum(dI) + dz == 0
        off = next(a for a, (j, q) in enumerate(idx) if j == i)
        Ii, Qi, zi, ci = I[off:off + K], Qa[off:off + K], c.zk * J[i], B[i] / J[i]
        Fl = [c.R[q] * Ii[q] for q in range(K)]
        # v = Q + sum_p v_p pi_pq , pi_pq = t_qp I_q*/F_p
        v = solve([[(1 if p == q else 0) - c.t[q][p] * Ii[q] / Fl[p] for p in range(K)] for q in range(K)], Qi)
        assert min(v) >= 0
        D = ci * c.de * zi
        tot += ci * (1 - X[i] / x) * dx + sum(v[q] / Fl[q] * (1 - Ii[q] / Is[q]) * dI[q] for q in range(K))
        if c.ty == "I":
            a, y = Ii
            al, ka, ga = c.t[0][1], c.rho[0], c.rho[1]
            r, gg, M = c.R[0], c.R[1], a + y
            th = a / M - ka * a / (ka * a + ga * y)
            ep, ve, de_, dv = Is[0] / a, Is[1] / y, dI[0] / a, dI[1] / y
            m = (1 - th) * ve + th * ep
            tot += th * M * D / (gg * y) * (1 - y / Is[1]) * dI[1]
            if m > 0:
                tot += B[i] / ((1 - th) * r) * (((1 - th) * dv + th * de_) / m - (1 - th) * dv / ve - th * de_ / ep)
        else:
            M = sum(Ii)
        tot += D * M / ((c.de + c.mu) * zi) * (1 - zi / z) * dz
    return tot


def run(mode, nets, states):
    bad = st = 0
    for _ in range(nets):
        net = network(mode)
        n, C, J, X, I = net[0], net[1], net[7], net[8], net[9]
        eq, o = [], 0
        for i, c in enumerate(C):
            eq.append([X[i]] + I[o:o + c.K] + [c.zk * J[i]])
            o += c.K
        assert vdot(net, eq) == 0
        hit = False
        for _ in range(states):
            hit |= vdot(net, [random_state(e) for e in eq]) > 0
            st += 1
        bad += hit
    print(f"{mode:7s}: V' > 0 (exact) in {bad} of {nets} networks, {st} states", flush=True)


def dome_example():
    """g(y) = y(101/100 - y) is concave with g(0) = 0 and positive on (0,1], but not increasing, so not (S).
    Two equal cities of type A infecting only each other: V' > 0, exact."""
    y, x, mu, ga = Q(19, 20), Q(7, 2000), Q(9, 10), Q(1, 10)
    z = 1 - x - y
    de = ga * y / z - mu
    g = lambda t: t * (Q(101, 100) - t)
    J, tot = (ga + mu) * y, Q(0)
    S = [(Q(2607, 10 ** 6), Q(19763, 20000)), (Q(5289, 10 ** 6), Q(18237, 20000))]
    for i in (0, 1):
        X, Y = S[i]
        Z = 1 - X - Y
        inc = J * X / x * g(S[1 - i][1]) / g(y)
        tot += (1 - x / X) * (mu * (1 - X) + de * Z - inc) + (1 - y / Y) * (inc - (ga + mu) * Y)
        tot += de * y / (de + mu) * (1 - z / Z) * (ga * Y - (de + mu) * Z)
    print("dome example: delta =", de, " V' =", tot, "=", float(tot))


dome_example()
run("ok", 1500, 25)
run("square", 200, 25)
run("dome", 300, 25)
run("kappa", 200, 25)
