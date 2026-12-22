"""Independent check of V' for SATZ.md (type I, type II with (P), mixed networks).

(1) V' has no logarithms, so for rational data its sign is decided exactly.  V' is built from the gradient of V as written in
    the text and from the general stage model of section 2 (any graph of stages, cycles included); nothing is simplified.
(2) The same states at 60 digits: V' against formula (1) + (2) + step 3/4 of the text.
(3) Controls that must produce V' > 0.
Type II data are rational because r_k and the zeros P_l are chosen and delta, m_k follow from partial fractions."""
import random, sys
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps = 60
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 46)
NETS = int(sys.argv[2]) if len(sys.argv) > 2 else 400


def rq(spread=3.0):
    return F(max(1, round(1000 * 2.718281828 ** R.gauss(0, spread / 2))), 1000)


def solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for i in range(n):
        p = next(k for k in range(i, n) if M[k][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for k in range(n):
            if k != i and M[k][i]:
                t = M[k][i]
                M[k] = [u - t * v for u, v in zip(M[k], M[i])]
    return [M[i][n] for i in range(n)]


def type1(bad=False):
    al, ga, de = rq(), rq(), rq(4)
    ka = ga * (F(R.randint(0, 20), 20) if not bad else 1 + rq(2))
    mu = R.choice([F(0), F(0), rq()])
    return dict(kind=1, al=al, ga=ga, ka=ka, de=de, mu=mu, b=[F(1), F(0)], t=[[F(0), al], [F(0), F(0)]], rho=[ka, ga])


def type2(bad=False):
    while True:
        K = R.randint(1, 3)
        pts = sorted({rq(3) for _ in range(2 * K)})
        if len(pts) < 2 * K:
            continue
        r, P = pts[0::2], pts[1::2]
        de = sum(P) - sum(r)
        if K > 1 and (P[0] <= de) != bad:
            continue
        if K == 1 and bad:
            continue
        m = []
        for k in range(K):
            v = F(1)
            for l in range(K):
                v *= (r[k] - P[l])
                if l != k:
                    v /= (r[k] - r[l])
            m.append(-v / de)
        assert sum(m) == 1 and min(m) > 0 and all(1 == de * sum(a / (p - q) for a, q in zip(m, r)) for p in P)
        break
    b, rho, cls = [], [], []
    for k in range(K):
        n = R.randint(1, 4)
        w = [F(R.randint(0, 3)) for _ in range(n)]
        w[0] += 1
        b += [m[k] * a / sum(w) for a in w]; rho += [r[k]] * n; cls += [k] * n
    n = len(b)
    t = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and cls[i] == cls[j] and (j == i + 1 or R.random() < .4):
                t[i][j] = rq()
    return dict(kind=2, r=r, P=P, m=m, de=de, mu=R.choice([F(0), F(0), rq()]), b=b, t=t, rho=rho, cls=cls)


def network(kinds, bad=False):
    cs = [(type1 if k == 1 else type2)(bad) for k in kinds]
    for c in cs:
        n = len(c["b"])
        c["out"] = [c["rho"][q] + c["mu"] + sum(c["t"][q]) for q in range(n)]
        unit = solve([[(c["out"][q] if q == p else F(0)) - c["t"][p][q] for p in range(n)] for q in range(n)], c["b"])
        zu = sum(a * b for a, b in zip(c["rho"], unit)) / (c["de"] + c["mu"])
        c["x"] = 1 / (1 + rq(4))
        c["J"] = (1 - c["x"]) / (sum(unit) + zu)
        c["I"], c["z"] = [u * c["J"] for u in unit], zu * c["J"]
    n = len(cs)
    W = []
    for i in range(n):
        row = [[rq(4) if R.random() < .4 else F(0) for _ in c["b"]] for c in cs]
        j = (i + 1) % n
        row[j][R.randrange(len(row[j]))] += rq(2)
        s = cs[i]["J"] / cs[i]["x"] / sum(w * v for r_, c in zip(row, cs) for w, v in zip(r_, c["I"]))
        W.append([[w * s for w in r_] for r_ in row])
    M = [[cs[i]["x"] * sum(w * v for w, v in zip(W[i][j], cs[j]["I"])) for j in range(n)] for i in range(n)]
    if n == 1:
        c_ = [F(1)]
    else:                                                    # sum_i c_i M_ij = c_j sum_l M_jl, c_0 = 1
        A = [[M[i][j] - (sum(M[j]) if i == j else 0) for i in range(1, n)] for j in range(1, n)]
        c_ = [F(1)] + solve(A, [-M[0][j] for j in range(1, n)])
    assert min(c_) > 0 and all(sum(c_[i] * M[i][j] for i in range(n)) == c_[j] * sum(M[j]) for j in range(n))
    for j, c in enumerate(cs):
        c["c"], c["B"], c["D"] = c_[j], c_[j] * c["J"], c_[j] * c["de"] * c["z"]
        q = range(len(c["b"]))
        c["Q"] = [sum(c_[i] * cs[i]["x"] * W[i][j][p] for i in range(n)) * c["I"][p] for p in q]
        c["Fl"] = [c["out"][p] * c["I"][p] for p in q]
        c["pi"] = [[c["t"][p][s] * c["I"][p] / c["Fl"][s] for p in q] for s in q]        # pi[q][p]
        c["v"] = solve([[(1 if s == p else 0) - c["pi"][p][s] for p in q] for s in q], c["Q"])
        assert sum(a * b * c["J"] / f for a, b, f in zip(c["v"], c["b"], c["Fl"])) == c["B"] and min(c["v"]) >= 0
    return cs, W


def state(cs):
    out = []
    sp = R.choice([.1, 1, 4, 9])
    for c in cs:
        base = [c["x"], c["z"]] + c["I"] if R.random() < .7 else [F(1)] * (2 + len(c["I"]))
        w = [b * rq(sp) for b in base]
        if R.random() < .25:                                  # infection almost gone
            w = w[:2] + [a / 10 ** 6 for a in w[2:]]
        s = sum(w)
        out.append([a / s for a in w])
    return out


def vdot(cs, W, X, g_z=1, logterm=1):
    """exact V'; None if some n_l <= 0 (V not defined there)."""
    tot = F(0)
    for i, c in enumerate(cs):
        x, z, I = X[i][0], X[i][1], X[i][2:]
        n = len(I)
        J = x * sum(w * a for row, Y in zip(W[i], X) for w, a in zip(row, Y[2:]))
        dx = c["mu"] * (1 - x) + c["de"] * z - J
        dI = [c["b"][q] * J + sum(c["t"][p][q] * I[p] for p in range(n)) - c["out"][q] * I[q] for q in range(n)]
        dz = sum(a * b for a, b in zip(c["rho"], I)) - (c["de"] + c["mu"]) * z
        assert dx + sum(dI) + dz == 0
        tot += c["c"] * (1 - c["x"] / x) * dx + sum(c["v"][q] / c["Fl"][q] * (1 - c["I"][q] / I[q]) * dI[q] for q in range(n))
        if c["kind"] == 1:
            a_, y_ = c["I"]
            M, p = a_ + y_, c["ka"] * a_ / (c["ka"] * a_ + c["ga"] * y_)
            th = a_ / M - p
            g, d, r = c["ga"] + c["mu"], c["de"] + c["mu"], c["al"] + c["ka"] + c["mu"]
            tot += c["D"] * th * M / (g * y_) * (1 - y_ / I[1]) * dI[1] + g_z * c["D"] * M / (d * c["z"]) * (1 - c["z"] / z) * dz
            e, v, de_, dv = I[0] / a_, I[1] / y_, dI[0] / a_, dI[1] / y_
            tot += logterm * c["B"] / ((1 - th) * r) * (((1 - th) * dv + th * de_) / ((1 - th) * v + th * e) - (1 - th) * dv / v - th * de_ / e)
            c["_"] = th
        else:
            Ns = 1 - c["x"]
            A = [sum(I[q] for q in range(n) if c["cls"][q] == k) for k in range(len(c["r"]))]
            dA = [sum(dI[q] for q in range(n) if c["cls"][q] == k) for k in range(len(c["r"]))]
            chk = F(0); c["_"] = []
            for P in c["P"]:
                S = sum(m / (P - r) ** 2 for m, r in zip(c["m"], c["r"]))
                cl = (P - c["de"]) / (c["de"] ** 2 * S * P)
                L = lambda AA, zz: P / (P - c["de"]) * (sum((1 - c["de"] / (P - r)) * a for r, a in zip(c["r"], AA)) + zz)
                ls = P * Ns / (P + c["mu"])
                lam, nl, dn = cl * ls / c["z"], L(A, z) / ls, L(dA, dz) / ls
                assert dn == (P + c["mu"]) * ((1 - x) / Ns - nl)                              # (4)
                chk += lam * nl
                if nl <= 0:
                    return None
                tot += g_z * c["D"] * lam * Ns / (P + c["mu"]) * (1 - 1 / nl) * dn
                c["_"].append((lam, nl))
            assert chk == z / c["z"] and sum(l for l, _ in c["_"]) == 1                       # u = sum lam n
    return tot


def formula(cs, W, X):
    """right hand side assembled from (1), (2) and steps 3, 4; returns (exact value, final upper bound)."""
    f = lambda q: mp.mpf(q.numerator) / q.denominator
    h = lambda r: f(r) - 1 - mp.log(f(r))
    ex = mp.mpf(0); up = mp.mpf(0)
    for i, c in enumerate(cs):
        x, z, I = X[i][0], X[i][1], X[i][2:]
        s, u = x / c["x"], z / c["z"]
        e = [a / b for a, b in zip(I, c["I"])]
        be = [(c["c"] * c["x"] * w * a, y / a) for row, k, Y in zip(W[i], cs, X) for w, a, y in zip(row, k["I"], Y[2:]) if w]
        phi = sum(b * q for b, q in be) / c["B"]
        j = phi * s
        n = range(len(I))
        N = sum(f(c["v"][q]) * (f(c["b"][q] * c["J"] / c["Fl"][q]) * h(j / e[q]) + sum(f(c["pi"][q][p]) * h(e[p] / e[q]) for p in n)) for q in n)
        N += f(c["B"]) * mp.log(f(phi)) - sum(f(b) * mp.log(f(q)) for b, q in be)
        N += f(c["c"] * c["mu"]) * (h(1 / s) + f(c["x"]) * h(s))
        H = lambda k: f(1 - x) * (h(k / s) + h(1 / k)) + f(x) * h(1 / s)
        ex -= N
        if c["kind"] == 1:
            th = c["_"]; M = sum(c["I"]); T = e[0] / e[1] - 1; t = th * T; w = t / (1 + t); tau = e[1] / u
            g, r = c["ga"] + c["mu"], c["al"] + c["ka"] + c["mu"]
            ex += -f(c["D"]) * (H(u) - f(th * M * T * (tau - 1))) + f(c["B"] * (w * (j / e[0] - 1) - g / r * w * T))
            E = h(1 + t) + H(u) - f(th * M * T * (tau - 1))
            assert E >= 0
            up -= f(c["D"]) * E
        else:
            q = f(c["D"]) * sum(f(l) * H(k) for l, k in c["_"])
            ex -= q; up -= q
    return ex, up


def batch(kinds, nets, bad=False, check=False, **kw):
    pos = st = skip = 0; err = mp.mpf(0); nethit = 0
    for _ in range(nets):
        cs, W = network(kinds(), bad)
        hit = False
        for _ in range(12):
            X = state(cs)
            v = vdot(cs, W, X, **kw)
            if v is None:
                skip += 1; continue
            st += 1; pos += v > 0; hit |= v > 0
            if check:
                ex, up = formula(cs, W, X)
                vv = mp.mpf(v.numerator) / v.denominator
                err = max(err, abs(vv - ex) / (1 + abs(ex)))
                assert vv <= up + mp.mpf(10) ** -40 * (1 + abs(up)) and up <= 0
        nethit += hit
    return f"V' > 0 in {pos} of {st} states, {nethit} of {nets} networks; not defined (some n_l <= 0): {skip}" + (f"; formula error {mp.nstr(err, 2)}" if check else "")


if __name__ == "__main__":
    one, two, mix = (lambda: [1] * R.randint(1, 3)), (lambda: [2] * R.randint(1, 3)), (lambda: [R.choice([1, 2]) for _ in range(R.randint(2, 4))])
    print("type I    ", batch(one, NETS, check=True), flush=True)
    print("type II(P)", batch(two, NETS, check=True), flush=True)
    print("mixed     ", batch(mix, NETS, check=True), flush=True)
    print("control, type I with kappa > gamma, same formulas:", batch(lambda: [1], NETS, bad=True), flush=True)
    print("control, type II with (P) violated:               ", batch(lambda: [2], NETS, bad=True), flush=True)
    print("control, half weight of return part, mixed:       ", batch(mix, NETS, g_z=F(1, 2)), flush=True)
    print("control, type I without the logarithmic term:     ", batch(lambda: [1], 6 * NETS, logterm=0), flush=True)
