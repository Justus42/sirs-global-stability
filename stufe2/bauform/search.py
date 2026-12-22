"""Search for weights of a rich family by linear programming with cutting planes.

    maximise t   s.t.   unit(phi(s_k)).w <= -t on all states found so far,  |w_j| <= 1,
                        weights of the Goh terms >= 0

"feasible" is a numerical hint (attacked again in attack2.py), "infeasible" is proven only after
exact.py has checked the multipliers with fractions.
"""
import time

import numpy as np
from scipy.optimize import linprog

from adversary import attack, clip, decode, encode, sample_states, unit
from family import GOH, System, family


def solve_lp(R, nonneg):
    m, k = R.shape
    kw = dict(A_ub=np.hstack([R, np.ones((m, 1))]), b_ub=np.zeros(m),
              bounds=[(0 if s else -1, 1) for s in nonneg] + [(-1, 1)])
    for method in ("highs-ds", "highs-ipm"):  # the simplex method sometimes stalls
        res = linprog(np.r_[np.zeros(k), -1.0], method=method, **kw, options=dict(
            primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9, time_limit=8))
        if res.status == 0:
            break
    if res.status != 0:
        raise ArithmeticError(res.message)
    return res.x[:-1], res.x[-1], -res.ineqlin.marginals


def local_cut(S, w):
    lam, V = np.linalg.eigh(np.tensordot(w, S.quad, axes=1))
    return V[:, -1], np.einsum("kij,i,j->k", S.quad, V[:, -1], V[:, -1])


def search(S, rng, max_iter=60, tol=1e-9, verbose=False, limit=60):
    nonneg = [f[0] in GOH for f in S.features]
    star = np.concatenate([S.y, S.z])
    q = sample_states(S, rng, 3000)
    Q, R = [q], [unit(S.phi(*decode(q)))]
    dirs = [np.eye(4)[i] + s * np.eye(4)[j] for i in range(4) for j in range(i + 1, 4) for s in (0, 1, -1)]
    dirs += list(rng.normal(size=(60, 4)))
    for d in dirs:
        R.append(unit(np.einsum("kij,i,j->k", S.quad, d, d)[None]))
        Q.append(encode(S.y[None] * (1 + 1e-5 * d[:2]), S.z[None] * (1 + 1e-5 * d[2:])))
    out = dict(status="undecided", t=0.0, it=0)
    t0 = time.time()
    for it in range(max_iter):
        if time.time() - t0 > limit:
            break
        A, P = np.vstack(R), np.vstack(Q)
        w, t, lam = solve_lp(A, nonneg)
        out.update(t=float(t), it=it + 1, w=w * S.scale, wn=w)
        if t < tol:
            use = lam > 1e-12
            out.update(status="infeasible", cert=P[use], lam=lam[use])
            return out
        act = A @ w > -t * 1.05
        near = np.max(abs(np.hstack(decode(P)[:2]) / star - 1), 1) < 1e-3
        qq, val = attack(S, w, rng, known=P[act & ~near])
        d, row = local_cut(S, w)
        loc = float(unit(row[None])[0] @ w)
        worst = max(loc, val.max())
        if verbose:
            print(it, len(A), f"t={t:.3e} worst={val.max():.3e} local={loc:.3e}",
                  np.array2string(np.hstack(decode(qq[val.argmax()][None])[:2])[0], precision=4), flush=True)
        if worst < 0:
            qq, val = attack(S, w, rng, m=70000, top=280, rounds=60, known=P[act & ~near])
            worst = max(loc, val.max())
            if worst < 0:
                out.update(status="feasible", worst=float(worst))
                return out
        R.append(unit(row[None]))
        Q.append(encode(S.y[None] * (1 + 1e-5 * d[:2]), S.z[None] * (1 + 1e-5 * d[2:])))
        keep = val > -t
        R.append(unit(S.phi(*decode(qq[keep]))))
        Q.append(qq[keep])
    return out


ZIEL = ([[11.308, 10.113], [33.151, 3.262]], [2.965, 1.509], [0.094, 0.176])

if __name__ == "__main__":
    import sys
    names = sys.argv[1:] or ["classical", "coupled", "q+logs"]
    for nm in names:
        t0 = time.time()
        S = System(*ZIEL, family(nm))
        o = search(S, np.random.default_rng(1), verbose=False)
        print(f"{nm:28s} dim={len(S.features):3d} {o['status']:10s} t={o['t']:.3e} it={o['it']} "
              f"worst={o.get('worst', 0):.2e} {time.time()-t0:.1f}s", flush=True)
