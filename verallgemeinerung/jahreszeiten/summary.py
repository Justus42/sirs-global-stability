"""Share of parameter sets by natural period, from results/survey_*.txt."""
import glob
import numpy as np

q = np.vstack([np.loadtxt(x) for x in sorted(glob.glob("results/survey_*.txt"))])
print(f"{len(q)} parameter sets, 8 starts each: sets with at least one start that has no yearly rhythm")
print("   T0 from   to  sets | eps = 0.1  0.3  0.6  1.0 | sets where only some starts do (0.1 0.3 0.6 1.0)")
for lo, hi in ((0, .5), (.5, .75), (.75, 1.25), (1.25, 1.75), (1.75, 2.5), (2.5, 3.5), (3.5, 99)):
    w = q[(q[:, 3] >= lo) & (q[:, 3] < hi)][:, 4:]
    print(f"   {lo:5} {hi:5} {len(w):5} | " + " ".join(f"{c:4}" for c in (w > 0).sum(0)) + " | " +
          " ".join(f"{c:4}" for c in ((w > 0) & (w < 8)).sum(0)))
print("exceptions below T0 = 0.75 (L D R0 T0 | starts):")
for r in q[(q[:, 3] < .75) & (q[:, 4:].max(1) > 0)]:
    print("  ", r)
