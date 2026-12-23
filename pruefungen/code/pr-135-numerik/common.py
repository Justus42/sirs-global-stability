"""File exchange between the Python drivers and the C++ programs, and the right-hand side in mpmath."""
import csv
import os

import mpmath as mp

from model import HERE, equilibrium, load

BUILD = os.environ.get("BUILD", "/tmp/pr135-build")


def scales(eq):
    """Equilibrium values rounded to 17 digits, used as exact scale factors."""
    return [mp.mpf(mp.nstr(v, 17)) for k in ("M", "C") for v in eq[k]]


def write_params(path, n, M, C, wM, wC, sc):
    with open(path, "w") as f:
        f.write(f"n {n}\nwM {mp.nstr(wM, 40)}\nwC {mp.nstr(wC, 40)}\n")
        for s, c in (("M", M), ("C", C)):
            for k, v in c.items():
                f.write(f"{k}{s} {mp.nstr(v, 40)}\n")
        for k, v in zip(("sxM", "syM", "szM", "sxC", "syC", "szC"), sc):
            f.write(f"{k} {mp.nstr(v, 40)}\n")


def write_state(path, X):
    with open(path, "w") as f:
        f.writelines(mp.nstr(v, 38, min_fixed=0, max_fixed=0) + "\n" for v in X)


def read_state(path):
    with open(path) as f:
        return [mp.mpf(line) for line in f]


def start_state(sc):
    with open(os.path.join(HERE, "input", "start_n400.csv")) as f:
        rows = list(csv.reader(f))[1:]
    return [mp.mpf(v) / s for row in rows for v, s in zip(row, sc)]


def field(X, n, M, C, wM, wC, sc):
    out = []
    for j in range(n):
        x, y, z, X2, Y2, Z2 = (X[6 * j + c] * sc[c] for c in range(6))
        F = wM * X[6 * ((j - 1) % n) + 4] * sc[4]
        G = wC * y
        f = [M["muS"] * (1 - x) - x * F + M["delta"] * z, x * F - (M["gamma"] + M["muI"]) * y,
             M["gamma"] * y - (M["delta"] + M["muR"]) * z,
             C["muS"] * (1 - X2) - X2 * G + C["delta"] * Z2, X2 * G - (C["gamma"] + C["muI"]) * Y2,
             C["gamma"] * Y2 - (C["delta"] + C["muR"]) * Z2]
        out += [v / s for v, s in zip(f, sc)]
    return out


def setup():
    n, M, C, wM, wC = load()
    eq = equilibrium(M, C, wM, wC)
    sc = scales(eq)
    os.makedirs(BUILD, exist_ok=True)
    p = os.path.join(BUILD, "params.txt")
    write_params(p, n, M, C, wM, wC, sc)
    return (n, M, C, wM, wC, sc), p
