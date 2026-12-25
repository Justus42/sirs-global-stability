"""General immunity curve G(age) instead of exponential: how much of it do exact weekly data with an annually
repeating beta pin down?  Linear programme, weekly model (52 weeks per year, one week infectious):
x[k+1] = b[k mod 52] x[k] S[k],  S[k] = 1 - sum_j G[j] x[k-j],  G[0] = 1, G non-increasing (optionally convex).
Every feasible (G2, h) reproduces x exactly with the positive annual beta b/h.
"""
import sys
import numpy as np
from scipy.optimize import linprog

W = 52


def epidemic(G, years, R0=2.0, a=0.1, x0=1e-3):
    n = years * W
    b = R0 * (1 + a * np.cos(2 * np.pi * np.arange(W) / W))
    x, S = np.zeros(n + 1), np.zeros(n)
    x[0] = x0
    for k in range(n):
        S[k] = 1 - G[:k + 1] @ x[k::-1]
        x[k + 1] = b[k % W] * x[k] * S[k]
    return x, S


def bounds(G, years, convex, ratio, c=1.0):
    n = years * W
    x, S = epidemic(G, years)
    X = np.zeros((n, n))
    for k in range(n):
        X[k, :k + 1] = x[k::-1]
    H = np.zeros((n, W))
    H[np.arange(n), np.arange(n) % W] = S
    Aeq, beq = np.c_[c * X, H], np.ones(n)                  # sum G2 x + h S = 1
    D = np.zeros((n - 1, n + W))
    D[np.arange(n - 1), np.arange(n - 1)] = -1
    D[np.arange(n - 1), np.arange(1, n)] = 1            # G2[j+1] <= G2[j]
    A = [D]
    if convex:
        A.append(D[:-1] - D[1:])                        # increments grow towards 0
    A = np.vstack(A)
    bnd = [(1, 1)] + [(0, 1)] * (n - 1) + [(1 / ratio, ratio)] * W
    res = []
    for sign in (1, -1):
        obj = np.zeros(n + W)
        obj[:n] = sign / W                                # mean immune time within the window, years
        r = linprog(obj, A_ub=A, b_ub=np.zeros(len(A)), A_eq=Aeq, b_eq=beq, bounds=bnd, method="highs")
        if r.x is None:
            return None
        G2 = r.x[:n]
        chk = epidemic_check(x, c * G2, years)
        res.append((sign * r.fun, np.argmax(G2 < .5) / W, G2, r.x[n:], chk))
    return G[:n].sum() / W, np.argmax(G < .5) / W, res


def epidemic_check(x, G2, years):
    """Largest year-to-year relative change of the reconstructed beta (zero for an exact twin)."""
    n = years * W
    S = np.array([1 - G2[:k + 1] @ x[k::-1] for k in range(n)])
    b = x[1:] / (x[:-1] * S)
    return np.abs(b[W:] / b[:-W] - 1).max()


if __name__ == "__main__":
    years = int(sys.argv[1])
    if len(sys.argv) > 2:                               # reporting rate unknown too: c = assumed / true infections
        G = np.exp(-np.arange(years * W + 1) / W)
        for c in (0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2, 1.3):
            q = bounds(G, years, False, 5.0, c)
            print(f"{years} years, monotone, c={c:.1f}: " + ("no curve fits exactly" if q is None else
                  f"possible mean {q[2][0][0]:.2f}..{q[2][1][0]:.2f} y, medians {q[2][0][1]:.2f}, {q[2][1][1]:.2f}, beta non-periodicity {q[2][0][4]:.0e}, {q[2][1][4]:.0e}"), flush=True)
        sys.exit()
    G = np.exp(-np.arange(years * W + 1) / W)           # true: exponential, mean about 1 year
    for convex in (False, True):
        m, med, res = bounds(G, years, convex, 3.0)
        print(f"{years} years, {'convex' if convex else 'monotone'} curves: true mean {m:.3f} y, median {med:.2f} y; possible mean "
              f"{res[0][0]:.3f}..{res[1][0]:.3f} y (medians there {res[0][1]:.2f}, {res[1][1]:.2f}); beta non-periodicity {res[0][4]:.0e}, {res[1][4]:.0e}")
