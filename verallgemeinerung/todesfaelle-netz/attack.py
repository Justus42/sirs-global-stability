"""Directed search for a violation of the full reduced inequality (8) of SATZ.md, all parameters free.

Differential evolution over s, ze, A, l, n, z*, psi, mu, ka in logarithmic coordinates, including the
limits where earlier storage functions failed.  Usage: attack.py SEED [old]   (old is a control)
"""
import sys
import numpy as np
from scipy.optimize import differential_evolution
from storage import h, phi, slope

np.seterr(all="ignore")
sig = lambda t: 1 / (1 + np.exp(-t))


def old(ze, l, n):
    m = (1 + n) * (ze - 1)
    return np.where((ze > 1) & (n < l), m / (1 + m) / (1 + l), slope(ze, l, n))


def jump(ze, l, n):
    return np.where((ze < 1) & (n < l) & ((1 + n) * (1 - ze) >= 1), 1 - 1 / ze, slope(ze, l, n))


def R(X, k):
    """largest loss of X N-type terms for g < 0: max over t of (1-k) X t/(1+t) - (t - ln(1+t))"""
    t = (np.sqrt(1 + 4 * (1 - k) * X) - 1) / 2
    return (1 - k) * X * t / (1 + t) - phi(t)


def value(v, g_of):
    ls, lz, lA, ll, lnu, lzs, lpsi, lmu, lk = v
    l, nu = np.exp(ll), np.exp(lnu)
    n = nu * l
    zs = np.exp(lzs) * (1 + n)
    psi, k = sig(lpsi), sig(lk)
    mu = min(k, (1 + n) / (1 + zs)) * sig(lmu)
    # s and ze: signed logarithmic scales around 1
    s = 1 + np.sign(ls) * np.exp(abs(ls) * 0.62 - 9) if ls > 0 else np.exp(-np.exp(abs(ls) * 0.62 - 9))
    ze = 1 + np.exp(abs(lz) * 0.62 - 9) if lz > 0 else np.exp(-np.exp(abs(lz) * 0.62 - 9))
    A = np.exp(lA * abs(np.log(s)) + 0.0) if lA != 0 else 1.0
    g = float(g_of(np.float64(ze), np.float64(l), np.float64(n)))
    N = 1 - l * (s - 1) - zs * (ze - 1) + psi * zs * ze * g
    if N < 0:
        return 1.0 + min(-N, 1e6)
    X = abs(g) * N
    cost = phi(np.sqrt(1 - k) * X) if g > 0 else R(X, k)
    Y = (1 + n) * (ze - 1) - n * (s - 1)
    E = h(A) + h(1 / s) + (1 / s - 1) * Y + g * (1 + Y - N) - cost
    E += mu * ((1 + zs) * (1 / s - 1) * (A - ze) + l * (s - A) ** 2 / (s * A) + (1 + l + zs) * (1 - A) ** 2 / (psi * A)
               + (1 / A - 1) * zs * ze * g + g * (N - ze))
    size = min(1, (s - 1) ** 2 / s) + min(1, h(ze) * min(1, 1 / (1 + l))) + 1e-13 * (1 + n + l)
    r = E / size
    return r if np.isfinite(r) else 1.0


def full(s, ze, A, l, n, zs, psi, mu, k, g_of):
    """value() at given parameters, as E itself"""
    g = float(g_of(np.float64(ze), np.float64(l), np.float64(n)))
    N = 1 - l * (s - 1) - zs * (ze - 1) + psi * zs * ze * g
    X = abs(g) * max(N, 0)
    cost = phi(np.sqrt(1 - k) * X) if g > 0 else R(X, k)
    Y = (1 + n) * (ze - 1) - n * (s - 1)
    E = h(A) + h(1 / s) + (1 / s - 1) * Y + g * (1 + Y - N) - cost
    return N, E + mu * ((1 + zs) * (1 / s - 1) * (A - ze) + l * (s - A) ** 2 / (s * A) + (1 + l + zs) * (1 - A) ** 2 / (psi * A)
                        + (1 / A - 1) * zs * ze * g + g * (N - ze))


def places():
    """the two critical places found by hand, for the theorem's g and for the rejected ones"""
    for n in (0.3, 1.0, 5.0):                      # delta = 0, z* large, l large, N near 0
        l, zs = 1e4, 1e8
        ze = (n - 1e-3) / (1 + n)
        lam = min(full(1 + y / l, ze, A, l, n, zs, 1 - 1e-12, (1 + n) / (1 + zs), 1.01 * (1 + n) / (1 + zs), slope)[1]
                  for A in np.sqrt(ze) * np.linspace(.8, 1.2, 41) for y in np.linspace(0.5, 1, 11))
        jmp = min(full(1 + y / l, ze, A, l, n, zs, 1 - 1e-12, (1 + n) / (1 + zs), 1.01 * (1 + n) / (1 + zs), jump)[1]
                  for A in np.sqrt(ze) * np.linspace(.8, 1.2, 41) for y in np.linspace(0.5, 1, 11))
        print(f"place 1, n = {n}: theorem {lam:.3g}, control jump {jmp:.3g}")
    for nu in (0.1, 0.5, 1 - 1e-9):                # mu = 1, z* small, l large, N near 0
        l = 1e4
        n = nu * l
        out = [min(full(1 + y / l, 1 + m / (1 + n), 1 + c / l, l, n, 1e-6, 1 - 1e-9, 1 - 1e-7, 1 - 1e-7, f)[1]
                   for m in (1, 2, 5, 50) for y in np.linspace(0.5, 1, 11) for c in np.linspace(0, 1, 11)) * l for f in (slope, old)]
        print(f"place 2, nu = {nu:.1f}: theorem {out[0]:.3g}/l, control old {out[1]:.3g}/l")


def main(seed, name=None):
    g_of = {None: slope, "old": old, "jump": jump}[name]
    box = [(-19, 20), (-19, 20), (-1.5, 1.5), (-4, 9), (-8, 3), (-9, 9), (-6, 12), (-6, 12), (-8, 8)]
    best = []
    for i in range(4):
        res = differential_evolution(value, box, args=(g_of,), seed=100 * seed + i, maxiter=500, popsize=20, tol=1e-12, polish=False)
        best.append(res.fun)
    print(f"seed {seed} {name or 'theorem'}: smallest values", " ".join(f"{x:.1e}" for x in sorted(best)))


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "1":
        places()
    main(int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
