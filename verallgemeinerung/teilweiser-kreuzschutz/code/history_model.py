"""History-based two-strain SIRS model with cross-protection only (relative susceptibilities a12, a21 in [0,1]).

Classes: S, I1, I2 (first infection), J1 (strain 1 after strain 2), J2 (strain 2 after strain 1), R1, R2, P (both).
a12: susceptibility to strain 2 of hosts protected against strain 1; a21 the reverse.
Loss of protection: closure "single" loses each protection separately (P->R2 at w1, P->R1 at w2),
closure "reset" loses everything at once (P->S at w3).
Every choice of forces of infection l1, l2 > 0 is an equilibrium for exactly one pair (R1, R2), so equilibria
are sampled directly. A second equilibrium for the same pair needs a sign change of the 7x7 determinant.
"""
import sys
import numpy as np


def equilibrium(p, closure):
    l1, l2, a12, a21, g1, g2, w1, w2, w3 = np.broadcast_arrays(*p)
    n = len(l1)
    M = np.zeros((n, 8, 8))

    def flow(a, b, r):
        M[:, a, a] -= r
        M[:, b, a] += r
    for a, b, r in ((0, 1, l1), (0, 2, l2), (1, 5, g1), (2, 6, g2), (5, 4, a12 * l2), (6, 3, a21 * l1),
                    (3, 7, g1), (4, 7, g2), (5, 0, w1), (6, 0, w2)):
        flow(a, b, r)
    if closure == "reset":
        flow(7, 0, w3)
    else:
        flow(7, 6, w1)
        flow(7, 5, w2)
    A, rhs = M.copy(), np.zeros((n, 8, 1))
    A[:, 7, :], rhs[:, 7] = 1, 1
    x = np.linalg.solve(A, rhs)[:, :, 0]
    b1, b2 = l1 / (x[:, 1] + x[:, 3]), l2 / (x[:, 2] + x[:, 4])
    J, d1, d2 = M.copy(), np.zeros((n, 8)), np.zeros((n, 8))
    d1[:, 0], d1[:, 1], d1[:, 6], d1[:, 3] = -x[:, 0], x[:, 0], -a21 * x[:, 6], a21 * x[:, 6]
    d2[:, 0], d2[:, 2], d2[:, 5], d2[:, 4] = -x[:, 0], x[:, 0], -a12 * x[:, 5], a12 * x[:, 5]
    for k in (1, 3):
        J[:, :, k] += b1[:, None] * d1
    for k in (2, 4):
        J[:, :, k] += b2[:, None] * d2
    return x, b1 / g1, b2 / g2, J[:, :7, :7] - J[:, :7, 7:8]


def invasion(R1, R2, p):
    """Invasion numbers: strain 1 into E2, strain 2 into E1."""
    _, _, a12, a21, g1, g2, w1, w2, _ = p
    return (R1 * (1 / R2 + a21 * (1 - 1 / R2) * g2 / (g2 + w2)),
            R2 * (1 / R1 + a12 * (1 - 1 / R1) * g1 / (g1 + w1)))


def draw(rng, n, kind):
    lu = lambda lo, hi: 10 ** rng.uniform(np.log10(lo), np.log10(hi), n)
    if kind == "wide":
        g2, w1, w2, w3 = lu(0.1, 10), lu(1e-4, 3), lu(1e-4, 3), lu(1e-4, 3)
    elif kind == "wide, equal rates":
        g2, w1 = np.ones(n), lu(1e-4, 3)
        w2 = w3 = w1
    else:  # moderate: recovery within factor 2, protection for 26 to 520 infectious periods
        g2, w1, w2, w3 = lu(0.5, 2), lu(1 / 520, 1 / 26), lu(1 / 520, 1 / 26), lu(1 / 520, 1 / 26)
    f = (0.01, 300) if kind != "moderate" else (0.05, 10)
    return (w1 * lu(*f), w2 * lu(*f), rng.random(n), rng.random(n), np.ones(n), g2, w1, w2, w3)


def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    for closure in ("single", "reset"):
        for kind in ("wide", "wide, equal rates", "moderate"):
            tot = fold = outside = unstable = 0
            best, arg = -1, None
            for _ in range(10):
                p = draw(rng, 100000, kind)
                x, R1, R2, T = equilibrium(p, closure)
                m = np.linalg.eigvals(T).real.max(1)
                i1, i2 = invasion(R1, R2, p)
                ok = (R1 < 20) & (R2 < 20)
                tot += ok.sum()
                fold += (ok & (np.linalg.det(T) >= 0)).sum()
                outside += (ok & (np.minimum(i1, i2) < 1 - 1e-9)).sum()
                u = ok & (m > 1e-10)
                unstable += u.sum()
                if u.any():
                    j = np.where(u)[0][m[u].argmax()]
                    if m[j] > best:
                        best, arg = m[j], [float(f"{np.broadcast_to(q, m.shape)[j]:.4g}") for q in p] + [
                            round(float(v), 4) for v in (R1[j], R2[j], i1[j], i2[j])]
            print(f"{closure:7s}{kind:18s} n={tot} determinant sign change={fold} outside mutual invasion={outside} "
                  f"unstable={unstable}")
            if arg:
                print("    most unstable: rate", f"{best:.3g}", "l1,l2,a12,a21,g1,g2,w1,w2,w3,R1,R2,inv1,inv2 =", arg)


if __name__ == "__main__":
    main()
