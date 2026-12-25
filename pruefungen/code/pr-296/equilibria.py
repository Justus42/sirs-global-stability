"""Points 1, 2 and 4: all equilibria of small networks by Newton from many starts (nothing assumed about their pattern),
compared with the list {e^T(B)}; eigenvalues of the Jacobian; and the size of the excursion from e^(T_max) after a small push."""
import itertools, sys, numpy as np
from sirs import *
rng = np.random.default_rng(int(sys.argv[1])); N = int(sys.argv[2])
def jac(W, g, d, y, z): x = 1 - y - z; q = W @ y; return np.block([[x[:, None] * W - np.diag(q + g), -np.diag(q)], [np.diag(g), -np.diag(d)]])
def newton_all(W, g, d):
    n = len(g); k = 1 + g / d; found = []
    for _ in range(1500):                       # g y = (1 - k y)(W y), unknown y only
        y = rng.random(n) / k * (rng.random(n) < rng.uniform(.2, 1)) * 10 ** rng.choice([rng.uniform(-1, 0, n), rng.uniform(-7, 0, n)])
        for _ in range(100):
            q = W @ y; G = (1 - k * y) * q - g * y; A = (1 - k * y)[:, None] * W - np.diag(k * q + g)
            try: s = np.linalg.solve(A, G)
            except np.linalg.LinAlgError: break
            y = y - s
            if abs(s).max() < 1e-14 * (1 + abs(y).max()): break
        else: continue
        if abs((1 - k * y) * (W @ y) - g * y).max() < 1e-12 and y.min() > -1e-10 and not any(abs(y - f).max() < 1e-8 for f in found): found.append(y)
    return found
resid = 0; nets = more = missing = wrongstab = 0; sizes = {}; total = 0
while nets < N:
    W, g, d, lab = network(rng, 5); n = len(g)
    if nets % 2 and sum(b for _, b in lab) < 2: continue          # every second network: at least two self-sustaining parts
    nets += 1; pats = {tuple(support(W, g, B, lab)) for r in range(1, n + 1) for B in itertools.combinations(range(n), r)}
    pats.add((False,) * n); th = {T: equilibrium(W, g, d, np.array(T))[0] for T in pats}; f = newton_all(W, g, d)
    more += sum(not any(abs(y - e).max() < 1e-7 for e in th.values()) for y in f); missing += sum(not any(abs(y - e).max() < 1e-7 for y in f) for e in th.values())
    resid = max([resid] + [abs(np.r_[field(W, g, d, y, g * y / d)]).max() for y in th.values()] + [float((y > 0).tolist() != list(T)) for T, y in th.items()])
    Tmax = tuple(support(W, g, range(n), lab)); sizes[len(th)] = sizes.get(len(th), 0) + 1; total += len(th)
    for T, y in th.items(): wrongstab += (np.linalg.eigvals(jac(W, g, d, y, g * y / d)).real.max() < 0) != (T == Tmax)
print(f"{nets} networks, {total} equilibria e^T, networks by number of equilibria {dict(sorted(sizes.items()))}")
print(f"  every e^T solves the equations up to {resid:.0e} and has y > 0 exactly on T")
print(f"  equilibria found by Newton that are not on the list: {more}; on the list but not hit by Newton: {missing}; sign of the leading eigenvalue against point 4: {wrongstab} wrong")
# stability with R0 exactly 1 in some parts, where eigenvalues decide nothing
rat = []
for _ in range(25):
    W, g, d, lab = network(rng, 6, critical=.6); n = len(g); y, z = equilibrium(W, g, d, support(W, g, range(n), lab)); ex = []
    p, q = rng.random(n), rng.random(n)
    for eta in (1e-2, 1e-4, 1e-6, 1e-8):
        y0 = np.where(y > 0, y * (1 + eta * (2 * p - 1)), eta * p); z0 = np.maximum(z + eta * (q - .5), 0); s = np.maximum(1, y0 + z0); y0, z0 = y0 / s, z0 / s
        S = run(W, g, d, y0, z0, np.r_[0.31, np.geomspace(1, 300 / min(g.min(), d.min()), 200)] + 5)
        ex.append(max(max(abs(a - y).max(), abs(b - z).max()) for a, b in S))
    rat.append(ex)
print("largest excursion from e^(T_max) for pushes 1e-2, 1e-4, 1e-6, 1e-8, parts with R0 = 1 included, 25 networks:", *(f"{m:.1e}" for m in np.max(rat, 0)))
