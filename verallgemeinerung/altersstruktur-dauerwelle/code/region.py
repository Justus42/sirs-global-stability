"""Feeds region.cpp with exact parameters (as enclosing pairs of doubles) and runs it.
Usage: python3 region.py EXAMPLE COMMAND ...   (commands: see region.cpp)
Environment: TUBE="UA UB DEL R1..R4 R1'..R4'": tube, zone, half-widths of start and image.
"""
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as Q

import flow

HERE = os.path.dirname(os.path.abspath(__file__))
TUBE = {1: "0.25 2 0.03 .01 .01 .01 .01 .01 .01 .01 .01", 2: "0.25 2 0.03 .01 .01 .01 .01 .01 .01 .01 .01"}


def pair(q):
    q, f = Q(q), float(q)
    lo = f if Q(f) <= q else math.nextafter(f, -math.inf)
    hi = f if Q(f) >= q else math.nextafter(f, math.inf)
    assert Q(lo) <= q <= Q(hi)
    return f"{lo.hex()} {hi.hex()}"


def main():
    ex = int(sys.argv[1])
    M = flow.example1() if ex == 1 else flow.example2()      # checks the equilibrium exactly
    a, b, c, k, g, e, m = M.q
    # flow.py uses I_i / I_i*; the logarithmic equations use the same coefficients
    data = [pair(x) for v in (a, b, c, k, g, e) for x in v] + [pair(x) for r in m for x in r]
    t = json.load(open(os.path.join(HERE, f"tube{ex}.json")))
    data += [float(x).hex() for x in t["l"]] + [float(x).hex() for r in t["c"] for x in r]
    data += [float(x).hex() for x in os.environ.get("TUBE", TUBE[ex]).split()]
    exe = os.path.join(HERE, "region")
    sys.exit(subprocess.run([exe, str(os.cpu_count())] + sys.argv[2:], input="\n".join(data), text=True).returncode)


if __name__ == "__main__":
    main()
