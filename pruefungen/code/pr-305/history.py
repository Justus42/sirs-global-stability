"""Reviewer's own search for counterexamples to Theorem 2 (history-based model), log variables for all infected classes.

Fixed-step RK4 in numba. Written from the equations, not from the author's programs.
Part 0: positive control (two equal strains, a12=a21=0: both must stay, ratio constant).
Part 1: E2 < 1, extreme corners a12, a21 in {0, 1, random, a21 up to 5}, strain 1 rare, strain 2 common.
Part 2: E2 = 1 exactly (slow decay expected), unless a12 = a21 = 0.
Part 3: E1, E2 > 1: does either strain ever vanish?  (persistence is only sketched in the pull request)
"""
import sys
import numpy as np
from numba import njit, prange


@njit(cache=True)
def f(z, q, d):
    b1, b2, a12, a21, g1, g2, w1, w2, w3, m, single = q
    S, R1, R2, P, f1, f2, u, v = z            # f1 = J1/Y1, f2 = J2/Y2, u = log Y1, v = log Y2
    F1, F2 = b1*np.exp(u), b2*np.exp(v)
    Y1, Y2 = np.exp(u), np.exp(v)
    if single > 0:
        d[0] = m*(1-S)-(F1+F2)*S+w1*R1+w2*R2
        d[1] = g1*(1-f1)*Y1-a12*F2*R1-(w1+m)*R1+w2*P
        d[2] = g2*(1-f2)*Y2-a21*F1*R2-(w2+m)*R2+w1*P
        d[3] = g1*f1*Y1+g2*f2*Y2-(w1+w2+m)*P
    else:
        d[0] = m*(1-S)-(F1+F2)*S+w1*R1+w2*R2+w3*P
        d[1] = g1*(1-f1)*Y1-a12*F2*R1-(w1+m)*R1
        d[2] = g2*(1-f2)*Y2-a21*F1*R2-(w2+m)*R2
        d[3] = g1*f1*Y1+g2*f2*Y2-(w3+m)*P
    d[4] = b1*(a21*R2-f1*(S+a21*R2))
    d[5] = b2*(a12*R1-f2*(S+a12*R1))
    d[6] = b1*(S+a21*R2)-g1-m
    d[7] = b2*(S+a12*R1)-g2-m


@njit(cache=True)
def run(z, q, T, h):
    """returns extrema of log Y1, log Y2 over the last half, final state, largest |mass - 1|"""
    n = int(T/h)
    k1, k2, k3, k4 = np.empty(8), np.empty(8), np.empty(8), np.empty(8)
    o = np.array([1e9, -1e9, 1e9, -1e9, 0.0])
    z = z.copy()
    for i in range(n):
        f(z, q, k1); f(z+h/2*k1, q, k2); f(z+h/2*k2, q, k3); f(z+h*k3, q, k4)
        z += h/6*(k1+2*k2+2*k3+k4)
        if 2*i > n:
            o[0] = min(o[0], z[6]); o[1] = max(o[1], z[6]); o[2] = min(o[2], z[7]); o[3] = max(o[3], z[7])
        if i % 100 == 0:
            o[4] = max(o[4], abs(z[0]+z[1]+z[2]+z[3]+np.exp(z[6])+np.exp(z[7])-1))
    return o, z


@njit(parallel=True, cache=True)
def many(Z, Q, T, H):
    n = len(Z)
    O, F = np.empty((n, 5)), np.empty((n, 8))
    for i in prange(n):
        O[i], F[i] = run(Z[i], Q[i], T[i], H[i])
    return O, F


def E(q):
    b1, b2, a12, a21, g1, g2, w1, w2, w3, m, _ = q.T
    R1, R2 = b1/(g1+m), b2/(g2+m)
    return (R1*(1/R2+a21*(1-1/R2)*g2/(g2+m+w2)), R2*(1/R1+a12*(1-1/R1)*g1/(g1+m+w1)), R1, R2)


def rates(rng, n):
    lu = lambda a, b: np.exp(rng.uniform(np.log(a), np.log(b), n))
    g2, w1, w2, w3 = lu(.2, 5), lu(3e-3, 2), lu(3e-3, 2), lu(3e-3, 2)
    m = np.where(rng.random(n) < .5, 0, lu(1e-4, 1e-1))
    life = (rng.random(n) < .2) & (m > 3e-3)      # lifelong protection
    w1, w2, w3 = [np.where(life, 0, w) for w in (w1, w2, w3)]
    a = rng.random((2, n))
    c = rng.integers(0, 3, (2, n))
    a = np.where(c == 0, 0, np.where(c == 1, 1, a))
    return a[0], a[1], np.ones(n), g2, w1, w2, w3, m, (rng.random(n) < .5)*1.0


def starts(rng, n, kind):
    x = np.maximum(rng.dirichlet(np.full(8, .5), n), 1e-9)       # S I1 I2 J1 J2 R1 R2 P
    if kind == "2 first":                                        # strain 1 arrives last and rare
        x[:, 1] *= 1e-6; x[:, 3] *= 1e-6
    x /= x.sum(1, keepdims=True)
    Y1, Y2 = x[:, 1]+x[:, 3], x[:, 2]+x[:, 4]
    return np.column_stack([x[:, 0], x[:, 5], x[:, 6], x[:, 7], x[:, 3]/Y1, x[:, 4]/Y2, np.log(Y1), np.log(Y2)])


def steps(q):
    return 0.25/(q[:, 0]+q[:, 1]+q[:, 4]+q[:, 5])


def main():
    rng = np.random.default_rng(305)
    # 0 control
    q = np.array([[2, 6, 0, 0, 1, 3, .02, .02, .02, 0, 1.0]]*4)
    z = starts(rng, 4, "random")
    o, F = many(z, q, np.full(4, 4000.), steps(q))
    print("control, equal strains without any second infection: log Y at the end", np.round(F[:, 6:], 2).tolist(), flush=True)
    # 1 and 2
    for part, name in ((1, "E2 in (0.8, 0.99)"), (2, "E2 = 1 exactly")):
        n = 900 if part == 1 else 300
        a12, a21, g1, g2, w1, w2, w3, m, s = rates(rng, n)
        a21 = np.where(rng.random(n) < .2, rng.uniform(1, 5, n), a21)     # enhancement in the other direction
        R1 = 1+np.exp(rng.uniform(np.log(.1), np.log(12), n))
        e = 1-np.exp(rng.uniform(np.log(1e-2), np.log(.2), n)) if part == 1 else np.ones(n)
        R2 = e/(1/R1+a12*(1-1/R1)*g1/(g1+m+w1))
        q = np.column_stack([R1*(g1+m), R2*(g2+m), a12, a21, g1, g2, w1, w2, w3, m, s])
        same = (a12 == 0) & (a21 == 0)
        ok = (R2 > .3) & ~(same & (part == 2))
        q, e = q[ok], e[ok]
        T = np.minimum(30/(q[:, 5]*(1-e)+1e-12), 2e4)+40/np.maximum(np.minimum(q[:, 6], q[:, 7])+q[:, 9], 3e-3)
        T = np.minimum(T, 5e3)
        bad = 0
        for kind in ("random", "2 first"):
            z = starts(rng, len(q), kind)
            o, F = many(z, q, T, steps(q))
            # W must fall at least at rate (1-E2)/R02: check the bound of the theorem itself
            al = 1-q[:, 2]*q[:, 4]/(q[:, 4]+q[:, 9]+q[:, 6])
            W0 = z[:, 7]/q[:, 1]-al*z[:, 6]/q[:, 0]+(1-al)/q[:, 4]*(z[:, 1]+z[:, 5]*np.exp(z[:, 7])+z[:, 3])
            WT = F[:, 7]/q[:, 1]-al*F[:, 6]/q[:, 0]+(1-al)/q[:, 4]*(F[:, 1]+F[:, 5]*np.exp(F[:, 7])+F[:, 3])
            R02 = q[:, 1]/(q[:, 5]+q[:, 9])
            H = steps(q)
            time = np.floor(T/H)*H                 # the time really reached; equality holds if a12 = a21 = 0
            slack = (W0-(1-e)/R02*time)-WT
            print(f"{name}, start {kind}: runs {len(q)}, not finite {np.sum(~np.isfinite(F).all(1))}, "
                  f"mass error {o[:, 4].max():.1e}, bound of the proof violated {np.sum(slack < -1e-6*(1+abs(WT)))} "
                  f"(smallest slack {slack.min():.1e}), "
                  f"largest log Y2 at the end {F[:, 7].max():.2f}, log Y2 above -10: {np.sum(F[:, 7] > -10)}, "
                  f"of these still falling {np.sum((F[:, 7] > -10) & (o[:, 3] > F[:, 7]+.01))}, "
                  f"smallest log Y1 over second half {o[:, 0].min():.1f}", flush=True)
    # 3
    n = 500
    a12, a21, g1, g2, w1, w2, w3, m, s = rates(rng, n)
    R1, R2 = 1+np.exp(rng.uniform(np.log(.1), np.log(12), (2, n)))
    q = np.column_stack([R1*(g1+m), R2*(g2+m), a12, a21, g1, g2, w1, w2, w3, m, s])
    e1, e2, _, _ = E(q)
    print("both unable to invade among", n, "draws:", int(np.sum((e1 < 1) & (e2 < 1))))
    q = q[(e1 > 1.02) & (e2 > 1.02)]
    z = starts(rng, len(q), "2 first")
    T = np.full(len(q), 5e3)
    o, F = many(z, q, T, steps(q))
    print(f"both can invade: runs {len(q)}, not finite {np.sum(~np.isfinite(F).all(1))}, "
          f"smallest log Y1, log Y2 at the end {F[:, 6].min():.1f} {F[:, 7].min():.1f}, over the second half "
          f"{o[:, 0].min():.1f} {o[:, 2].min():.1f}, still oscillating (range > 0.2) "
          f"{np.sum((o[:, 1]-o[:, 0] > .2) | (o[:, 3]-o[:, 2] > .2))}")


main()
