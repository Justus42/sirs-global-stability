"""Cross-check of region.cpp against the independent high-precision integrator in flow.py.

For random single starts in the region, region.cpp encloses the return point of a tiny piece
of the tube (all half-widths 1e-9). The Arb integrator (other variables, other arithmetic,
other step control) computes the same return point; it must lie in that enclosure.
Usage: python3 crosscheck.py EXAMPLE [number of starts]
"""
import json
import random
import re
import subprocess
import sys

from flint import arb, ctx

import flow

ex = int(sys.argv[1])
num = int(sys.argv[2]) if len(sys.argv) > 2 else 6
ctx.prec = 200
M = flow.example1() if ex == 1 else flow.example2()
M.set_prec()
t = json.load(open(f"tube{ex}.json"))
l, c = [arb(v) for v in t["l"]], [[arb(v) for v in r] for r in t["c"]]
E, IDX = [1, 1, 1, 0, 0, 0], (0, 1, 3, 4)


def pol(q, u):
    r = arb(0)
    for a in reversed(q):
        r = r * u + a
    return r


def ret(u, w):
    z = [arb(0)] * 6
    for n, i in enumerate(IDX):
        z[i] = pol(c[n], u) + w[n]
    z[2] = 1 + (u - sum(l[i] * (z[i] - E[i]) for i in IDX)) / l[2]
    y = z[:3] + [v.exp() for v in z[3:]]
    h, s = arb(2) ** -11, 0
    while True:                                   # fixed steps until the next upward crossing
        y1, _ = M.flow(y, h, 24)
        s += 1
        if s > 40 and y[5] < 1 and y1[5] > 1:
            break
        y = y1
    lo, hi = arb(0), h
    for _ in range(110):                          # bisection for the crossing time
        m = arb(((lo + hi) / 2).mid())
        lo, hi = (m, hi) if M.flow(y, m, 24)[0][5] < 1 else (lo, m)
    y, _ = M.flow(y, lo.union(hi), 24)
    z = y[:3] + [v.log() for v in y[3:]]
    u1 = sum(l[i] * (z[i] - E[i]) for i in range(5))
    return u1, [z[i] - pol(c[n], u1) for n, i in enumerate(IDX)]


random.seed(1)
for _ in range(num):
    u = random.uniform(.2, 2)
    du = 1e-9
    r = subprocess.run([sys.executable, "region.py", str(ex), "tube", "1", "0", repr(u - du), repr(u + du)], text=True,
                       capture_output=True, env={"TUBE": "0.01 3 0 1e-9 1e-9 1e-9 1e-9 1 1 1 1", "DEGREE": "2", "PRINT": "1"}).stdout
    n = [float(x) for x in re.findall(r"-?\d+\.\d+e[+-]\d+", r.split("exact")[1])]
    u1, w1 = ret(arb(u), [arb(0)] * 4)
    ok = n[0] <= u1 <= n[1] and all(n[2 + 2 * k] <= w1[k] <= n[3 + 2 * k] for k in range(4))
    print(f"u = {u:.6f}: Arb u' = {u1.str(16, radius=False)}, region.cpp [{n[0]:.12f}, {n[1]:.12f}], "
          f"widths <= {max(n[2 * k + 1] - n[2 * k] for k in range(5)):.1e}: {'agree' if ok else 'DISAGREE'}")
    assert ok
