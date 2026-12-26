"""Longer run of the case tau = 1 from two different starts: does the iteration settle on a wave?"""
import fixed_point as fp, re, inspect
from multiprocessing import Pool
src = inspect.getsource(fp.solve).replace("range(400):\n        j, s", "range(NIT):\n        j, s").replace('< .05, 1., 1e-60)', '< WID, 1., 1e-60)')
def run(a):
    ns = dict(np=fp.np, NIT=a[1], WID=a[2]); exec(src, ns); return a, ns["solve"](a[0])
if __name__ == "__main__":
    J = [((12., 1e-6, 1 / 16, .1, 1., "pulse"), n, w) for n, w in ((1000, .05), (2500, .05), (2500, .1))] + [((30., 1e-10, 1 / 16, .05, 1., "pulse"), 2500, .05)]
    with Pool(4) as p:
        for a, r in p.imap(run, J): print("R=%g eps=%g start width %.2f | %d steps, last change %.0e | gap mass/R %.2e, min F/mean %.1e | c %.4f, Psi %.4f" % (a[0][0], a[0][3], a[2], r[1], r[2], r[3], r[4], r[5], r[8]), flush=True)
