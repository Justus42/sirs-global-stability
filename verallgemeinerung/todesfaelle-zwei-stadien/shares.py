"""Small disturbances when infection depends on shares, a_j/N_j and y_j/N_j. Same test as local.py: relative response
of a/N and of y/N to an oscillating force of infection. Below 1 everywhere: no network can be unstable.
C: constant immigration. B: births b N, equations for the shares."""
import sys

import numpy as np

from model import derived, random_city

W = np.exp(np.linspace(-12, 12, 700))


def response(c, F, kind, b=1.0):
    r, rho, e = derived(c)
    A = np.array([[-c["mu"] - c["nu"] - F, 0, 0, c["dl"]], [F, -r, 0, 0], [0, c["al"], -rho, 0],
                  [c["nu"], c["ka"], c["ga"], -e]])
    if kind == "C":
        u = np.linalg.solve(A, [-1.0, 0, 0, 0])
        M = A
    else:
        A[0] += b
        v, V = np.linalg.eig(A)
        k = np.argmax(v.real)
        u = V[:, k].real
        g = v[k].real
        M = A - g * np.eye(4)
    u = u / u.sum()
    B = np.array([-F * u[0], F * u[0], 0, 0])
    if kind == "B":  # u' = A u - (1.A u) u on sum 1
        one = np.ones(4)
        M = M - np.outer(u, one @ A)
        B = B - u * B.sum()
    s = 1j * W
    X = np.linalg.solve(s[:, None, None] * np.eye(4) - M, np.broadcast_to(B, (len(W), 4))[..., None].astype(complex))[..., 0]
    N = X.sum(1) if kind == "C" else 0
    return u, abs(X[:, 1] / u[1] - N), abs(X[:, 2] / u[2] - N)


def survey(kind, n, label, change, spread=4.0):
    rng = np.random.default_rng(11)
    top, bad, slow, who = [0, 0], [0, 0], [0, 0], [None, None]
    for _ in range(n):
        c = change(random_city(rng, spread), rng)
        F, b = np.exp(rng.uniform(-6, 6)), np.exp(rng.uniform(-spread, spread))
        _, *g = response(c, F, kind, b)
        for k in (0, 1):
            m = g[k].max()
            bad[k] += m > 1 + 1e-6
            slow[k] += g[k][0] > 1 + 1e-6
            if m > top[k]:
                top[k], who[k] = m, (c, F, b, W[g[k].argmax()])
    print(f"{kind}, {label}: cities {n}, response of a/N above 1 in {bad[0]} (largest {top[0]:.5f}), "
          f"of y/N in {bad[1]} (largest {top[1]:.5f}), already for slow changes in {slow[0]} and {slow[1]}")
    for k in (0, 1):
        if bad[k]:
            c, F, b, w = who[k]
            print("    ", "ay"[k], {q: float(f"{x:.3g}") for q, x in c.items()}, f"F {F:.3g} b {b:.3g} w {w:.3g}")


def only_second(c, rng):
    c["da"] = 0.0
    return c


def only_first(c, rng):
    c["da"], c["dy"] = float(np.exp(rng.uniform(-4, 4))), 0.0
    return c


def none(c, rng):
    c["da"] = c["dy"] = 0.0
    return c


def both(c, rng):
    c["da"] = c["dy"]
    return c


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    for kind in "CB":
        survey(kind, n, "no disease deaths", none)
        survey(kind, n, "deaths only in the second stage", only_second)
        survey(kind, n, "equal death rate in both stages", both)
        survey(kind, n, "deaths only in the first stage", only_first)
