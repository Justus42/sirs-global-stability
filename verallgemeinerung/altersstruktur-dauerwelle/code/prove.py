"""Runs region.cpp for all statements of BEWEIS.md, Section 5, and checks that they fit together.
Usage: python3 prove.py EXAMPLE chain | tube | box | control
  tube   N_0 -> N_0 with drift towards |u - 1| <= 0.03                        (about a minute on 4 cores)
  chain  the images shrink onto the cycle, contraction in the last zone       (seconds)
  control  two false statements, both must be refused                          (seconds)
  box    the six-dimensional box Q of starts flows into N_0                   (about a minute)
"""
import math
import os
import re
import subprocess
import sys

R0 = ".02 .02 .04 .04"
# name, UA UB DEL, half-widths of start, half-widths required of the image, degree, pieces, depth
TUBE = [("N_0", ".25 2 .03", R0, R0, 6, 90, 3)]
CHAIN = [("N_0 near u = 1", ".96 1.04 0", R0, ".003 .003 .003 .003", 6, 4, 2),
         ("N_1", ".96 1.04 0", ".003 .003 .003 .003", "3e-4 3e-4 3e-4 3e-4", 4, 8, 2),
         ("N_2", ".96 1.04 0", "3e-4 3e-4 3e-4 3e-4", "3e-5 3e-5 3e-5 3e-5", 4, 16, 2),
         ("N_3", ".96 1.04 0", "3e-5 3e-5 3e-5 3e-5", "1e-5 1e-5 1e-5 1e-5", 4, 16, 2),
         ("N_4", ".96 1.04 .001", "1e-5 1e-5 1e-5 1e-5", "1e-5 1e-5 1e-5 1e-5", 4, 30, 3)]
PERIOD = {1: 0.242160742, 2: 0.240110433}                     # from orbit.py, error below 1e-8
CENTRE = {1: (1.4067, 1.5617, 1.5211, -.0209, .0332, 0.0), 2: (1.3794, 1.5208, 1.4834, -.0177, .0315, 0.0)}


def region(ex, tube, deg, *cmd):
    here = os.path.dirname(os.path.abspath(__file__))
    r = subprocess.run([sys.executable, os.path.join(here, "region.py"), str(ex), *map(str, cmd)], text=True,
                       capture_output=True, env=dict(os.environ, TUBE=tube, DEGREE=str(deg), WINDOW="1"))
    print("   ", r.stdout.strip().replace("\n", "\n    "), r.stderr, flush=True)
    assert r.returncode == 0, "NOT PROVED"
    return r.stdout


def main():
    ex, what = int(sys.argv[1]), sys.argv[2]
    print(f"Example {ex}, {what}")
    if what in ("tube", "chain"):
        for name, z, r, ro, deg, n, d in TUBE if what == "tube" else CHAIN:
            print(f"  {name}: UA UB DEL = {z}, half-widths {r} -> {ro}, degree {deg}")
            out = region(ex, f"{z} {r} {ro}", deg, "tube", n, d)
        if what == "chain":
            out2 = region(ex, ".96 1.04 .001 " + "1e-5 " * 8, 4, "dp", 400, .3, .3, .3, .3)
            # one single return map: the crossings used for N_4 -> N_4 near u = 1 and the period of
            # orbit.py lie in the window of times where every start of the zone crosses exactly once
            num = lambda t, s: [float(x) for x in re.search(t + r" \[([\d.]+), ([\d.]+)\]", s).groups()]
            h, w = num("centre zone: crossing times in", out), num("common window", out2)
            assert w[0] + 1e-8 < min(h[0], PERIOD[ex]) and max(h[1], PERIOD[ex]) < w[1] - 1e-8, "different returns"
            print("  same return on all pieces, and it is the period of orbit.py")
    elif what == "control":
        r = " ".join([R0, R0])
        # no trapping tube without the cycle in it, and no image thinner than it really is
        for z, a in ((".5 .9 0 " + r, (".8", ".9")), (f".25 2 .03 {R0} 1e-7 1e-7 1e-7 1e-7", (".5", ".52"))):
            try:
                region(ex, z, 5, "tube", 2, 2, *a)
            except AssertionError:
                print("  refused, as it should be")
            else:
                sys.exit("control failed: a false statement was accepted")
        return
    else:
        q = 0.02
        a = [v for c in CENTRE[ex] for v in (c - q, c + q)]
        print("  Q: S_i / S_i* in", [[round(c - q, 4), round(c + q, 4)] for c in CENTRE[ex][:3]])
        print("     I_i / I_i* in", [[round(math.exp(c - q), 4), round(math.exp(c + q), 4)] for c in CENTRE[ex][3:]])
        region(ex, f".25 2 .03 {R0} {R0}", 5, "box", 6, 2, *a)
    print("  PROVED")


main()
