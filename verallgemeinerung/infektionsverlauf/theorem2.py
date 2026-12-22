"""Theorem 2 (severity classes): V' computed directly from the model.

City i: classes k = 1..K, chosen with probability m_k at infection; class k is a chain of stages, every stage
recovers directly at the same rate r_k; every stage has its own infectivity.  One immune stage, rate delta.
Condition: smallest zero P_1 of 1 = delta * sum m_k/(P - r_k) exceeds delta (sufficient: delta < min r_k).
Also: networks that mix such cities with SAIRS cities (kappa <= gamma), and SAIRS with kappa > gamma as a two-class model.
"""
import sys
import numpy as np
from scipy.optimize import brentq

h = lambda r: r - 1 - np.log(r)


def roots(m, r, delta):
    """zeros of 1 - delta*sum m/(P-r), one in every interval (r_k, r_{k+1}) and one beyond max r."""
    o = np.argsort(r)
    m, r = m[o], r[o]
    f = lambda P: 1 - delta * np.sum(m / (P - r))
    out = []
    for k in range(len(r)):
        lo = r[k]
        hi = r[k + 1] if k + 1 < len(r) else r[k] + 2 * delta + 1
        e = 1e-13 * (hi - lo)
        out.append(brentq(f, lo + e, hi - e if k + 1 < len(r) else hi, xtol=1e-15, rtol=1e-14, maxiter=500))
    return np.array(out)


def city(rng, ok=True):
    K = rng.integers(1, 4)
    while True:
        m = rng.dirichlet(np.ones(K))
        r = np.exp(rng.normal(size=K) * 1.5)
        delta = np.exp(rng.normal() * 2)
        if K > 1 and (np.diff(np.sort(r)) / np.sort(r)[1:]).min() < .05 or m.min() < .02:
            continue
        P = roots(m, r, delta)
        if (P[0] > delta * 1.02) == ok:
            break
    st = [rng.integers(1, 4) for _ in range(K)]
    prog = [np.r_[np.exp(rng.normal(size=s - 1) * 1.5), 0] for s in st]
    return dict(K=K, m=m, r=r, delta=delta, P=P, st=st, prog=prog, mu=np.exp(rng.normal()) * rng.choice([0, 0, 1]),
                x=1 / (1 + np.exp(rng.normal() * 2)))


def sairs_city(rng):
    """Theorem 1 city: a -> y with rate al, direct recovery ka <= ga; stored as two one-stage classes plus T[0, 1]."""
    al, ga, de = np.exp(rng.normal(size=3) * 1.5)
    return dict(K=2, m=np.array([1., 0.]), r=np.array([ga * rng.random(), ga]), delta=de, P=None, st=[1, 1], al=al,
                prog=[np.zeros(1), np.zeros(1)], mu=np.exp(rng.normal()) * rng.choice([0, 0, 1]), x=1 / (1 + np.exp(rng.normal() * 2)))


def build(rng, n, ok=True, mixed=False):
    cs = [sairs_city(rng) if mixed and i % 2 == 0 else city(rng, ok) for i in range(n)]
    off = 0
    for c in cs:
        q = sum(c["st"])
        T = np.zeros((q, q))                              # T[p, q]: flow rate p -> q
        cls, out, b = np.zeros(q, int), np.zeros(q), np.zeros(q)
        i = 0
        for k in range(c["K"]):
            b[i] = c["m"][k]
            for s in range(c["st"][k]):
                cls[i], out[i] = k, c["prog"][k][s] + c["r"][k] + c["mu"]
                if s + 1 < c["st"][k]:
                    T[i, i + 1] = c["prog"][k][s]
                i += 1
        if "al" in c:
            T[0, 1] = c["al"]
            out[0] += c["al"]
        unit = np.linalg.solve(np.diag(out) - T.T, b)     # compartments per unit incidence
        zu = (c["r"][cls] * unit).sum() / (c["delta"] + c["mu"])
        J = (1 - c["x"]) / (unit.sum() + zu)
        c.update(T=T, cls=cls, out=out, b=b, I=unit * J, z=zu * J, J=J, sl=slice(off, off + q))
        off += q
    W = np.exp(rng.normal(size=(n, off)) * 1.5) * (rng.random((n, off)) < .5)
    for i in range(n):                                    # ring keeps the network irreducible
        W[i, cs[(i + 1) % n]["sl"].start + rng.integers(0, cs[(i + 1) % n]["sl"].stop - cs[(i + 1) % n]["sl"].start)] += .3
    Ist = np.concatenate([c["I"] for c in cs])
    xs, Js = np.array([c["x"] for c in cs]), np.array([c["J"] for c in cs])
    W *= (Js / xs / (W @ Ist))[:, None]
    b0 = xs[:, None] * W * Ist
    M0 = np.array([[b0[i, c["sl"]].sum() for c in cs] for i in range(n)])
    c_ = np.abs(np.linalg.svd(M0.T - np.diag(M0.sum(1)))[2][-1])
    beta = c_[:, None] * b0
    return cs, W, c_, beta


def lyap(cs, W, c_, beta, X, Z, wrong=1.0):
    """X: compartments (q, states), Z: (n, states).  Returns V' (from the model), formula, validity mask."""
    x = np.array([1 - X[c["sl"]].sum(0) - z for c, z in zip(cs, Z)])
    f = W @ X
    Q = beta.sum(0)
    Vd = Fo = 0
    good = np.ones(X.shape[1], bool)
    Ist = np.concatenate([c["I"] for c in cs])
    E = X / Ist[:, None]
    le = np.log(E)
    for i, c in enumerate(cs):
        I, z, J = X[c["sl"]], Z[i], x[i] * f[i]
        xs, D, B = c["x"], c_[i] * c["delta"] * c["z"], c_[i] * c["J"]
        N, Ns = 1 - x[i], 1 - xs
        dI = c["b"][:, None] * J + c["T"].T @ I - c["out"][:, None] * I
        rec = (c["r"][c["cls"]][:, None] * I).sum(0)
        dz = rec - (c["delta"] + c["mu"]) * z
        dx = c["mu"] * (1 - x[i]) + c["delta"] * z - J
        e = E[c["sl"]]
        # weights of the infection part: v = (Id - pi^T)^{-1} Q,  pi[q, p] = share of inflow of q coming from p
        flow = c["out"] * c["I"]
        pi = (c["T"] * c["I"][:, None]).T / flow[:, None]
        v = np.linalg.solve(np.eye(len(flow)) - pi.T, Q[c["sl"]])
        Vd = Vd + c_[i] * (1 - xs / x[i]) * dx + ((v / flow)[:, None] * (1 - 1 / e) * dI).sum(0)
        s, j = x[i] / xs, J / c["J"]
        if "al" in c:                                     # return part of Theorem 1, with the logarithmic term
            aS, yS = c["I"]
            M, p, g, r = aS + yS, c["r"][0] * aS / (c["r"] @ c["I"]), c["out"][1], c["out"][0]
            k = aS - p * M
            th, y, T = k / M, I[1], e[0] / e[1] - 1
            Vd = Vd + D * k / (g * yS) * (1 - 1 / e[1]) * dI[1]
            Vd = Vd + wrong * D * M / ((c["delta"] + c["mu"]) * c["z"]) * (1 - c["z"] / z) * dz
            Vd = Vd + B / r * th * T / (1 + th * T) * (dI[0] / I[0] - dI[1] / y)
            continue
        # return part: n_l = linear functional of class totals and z
        dl, P, r = c["delta"], c["P"], c["r"]
        tot = np.array([I[c["cls"] == k].sum(0) for k in range(c["K"])])
        dtot = np.array([dI[c["cls"] == k].sum(0) for k in range(c["K"])])
        ell = (P[:, None] / (P[:, None] - dl)) * (1 - dl / (P[:, None] - r[None]))
        lz = P / (P - dl)
        cl = (P - dl) / (dl ** 2 * (c["m"][None] / (P[:, None] - r[None]) ** 2).sum(1)) / P
        norm = P * Ns / (P + c["mu"])
        lam = cl * norm / c["z"]
        nl = (ell @ tot + lz[:, None] * z) / norm[:, None]
        dnl = (ell @ dtot + lz[:, None] * dz) / norm[:, None]
        assert abs(lam.sum() - 1) < 1e-6 and (P[0] <= dl or (lam > 0).all())
        assert np.allclose(lam @ nl, z / c["z"], rtol=1e-5, atol=1e-5 * abs(nl).max())
        assert np.allclose(dnl, (P + c["mu"])[:, None] * (N / Ns - nl), rtol=1e-5, atol=1e-5 * abs(dnl).max())
        good &= (nl > 1e-9).all(0)
        with np.errstate(all="ignore"):
            Vd = Vd + D * (lam * Ns / (P + c["mu"])) @ ((1 - 1 / nl) * dnl)
            base = (1 - x[i]) * (h(nl / s) + h(1 / nl)) + x[i] * h(1 / s)
            Fo = Fo - D * lam @ base
        phi = (beta[i] @ E) / B
        Fo = Fo - (B * np.log(phi) - beta[i] @ le) - c_[i] * c["mu"] * (h(1 / s) + xs * h(s))
        lin = np.log(e)
        Fo = Fo - ((v * pi[np.arange(len(v)), :].T).T[:, :, None] * h(e[None, :, :] / e[:, None, :])).sum((0, 1))
        Fo = Fo - ((v * (1 - pi.sum(1)))[:, None] * h(j / e)).sum(0)
    return Vd, Fo, good, x


def states(rng, cs, m):
    out, Z = [], []
    kind = rng.choice([.05, .5, 2, 5], size=m)
    for c in cs:
        b = np.r_[c["I"], c["z"], c["x"]][:, None]
        S = np.where(rng.random((1, m)) < .7, b, 1.) * np.exp(rng.normal(size=(len(b), m)) * kind)
        S /= S.sum(0)
        out.append(S[:-2])
        Z.append(S[-2])
    return np.concatenate(out), np.array(Z)


def search(seed, nets, ok=True, mixed=False, wrong=1.0):
    rng = np.random.default_rng(seed)
    hit = tot = 0
    err, worst = 0, -np.inf
    for _ in range(nets):
        S = build(rng, rng.integers(2, 5) if mixed else rng.integers(1, 5), ok, mixed)
        X, Z = states(rng, S[0], 2000)
        V, Fo, good, x = lyap(*S, X, Z, wrong)
        good &= (x > 1e-7).all(0) & (X > 1e-7).all(0) & (Z > 1e-9).all(0)
        if not good.any():
            continue
        sc = S[2] @ np.array([c["J"] for c in S[0]]) * (1 + 1 / np.minimum(X.min(0), x.min(0)))
        if ok and not mixed:
            err = max(err, (abs(V - Fo) / (sc + abs(Fo)))[good].max())
        t = (V / sc)[good]
        tot += good.sum()
        hit += (t > 1e-8).any()
        worst = max(worst, t.max())
    return hit, tot, "largest scaled V'", worst, "formula error", err


def sairs(seed, cases):
    """SAIRS with kappa > gamma is a two-class model: class 1 (share al/(al+ka-ga)): a1 -> y with rate al+ka-ga, direct
    recovery ga in both stages; class 2: a2 with recovery al+ka.  Checks the reduction and that P_1 > delta is the
    same as delta*kappa < gamma*(alpha+kappa)."""
    rng = np.random.default_rng(seed)
    worst = wrong = holds = 0
    for _ in range(cases):
        al, ga, de = np.exp(rng.normal(size=3) * 1.5)
        mu = rng.choice([0, 1]) * np.exp(rng.normal())
        ka = ga * (1 + np.exp(rng.normal() * 1.5))
        w = al + ka - ga
        m = np.array([al, ka - ga]) / w
        J, a, y, z = rng.random(4)
        a1, a2 = m * a
        d1, d2 = m[0] * J - (w + ga + mu) * a1, m[1] * J - (al + ka + mu) * a2
        da, dy = J - (al + ka + mu) * a, al * a - (ga + mu) * y
        res = [d1 - m[0] * da, d2 - m[1] * da, w * a1 - (ga + mu) * y - dy, ga * (a1 + y) + (al + ka) * a2 - (ka * a + ga * y)]
        worst = max(worst, max(map(abs, res)) / (1 + al + ka + ga + mu))
        cond = de * ka < ga * (al + ka)
        holds += cond
        wrong += cond != (roots(m, np.array([ga, al + ka]), de)[0] > de)
    return "reduction error", worst, "| condition holds in", int(holds), "| criteria disagree in", int(wrong)


if __name__ == "__main__":
    s = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    print("Theorem 2: networks with V' > 0 / states /", *search(s, 700))
    print("control, condition violated:              ", *search(s, 700, ok=False))
    print("mixed with Theorem 1 cities:              ", *search(s, 700, mixed=True)[:4])
    print("control, mixed, G(z) weight times 0.5:    ", *search(s, 700, mixed=True, wrong=0.5)[:4])
    print("SAIRS, kappa > gamma, 20000 cases:", *sairs(s, 20000))
