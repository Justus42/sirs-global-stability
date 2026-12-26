"""Step (e) of Theorem 3: do neighbouring pieces of the contraction zone use the same return to the section?

Patches a temporary copy of region.cpp: wider time window (tau = 4 g / I3' instead of 1.2 g / I3') and one
printed line per piece.  In piece k every orbit crosses the section in t_k +- d_k, and I_3 increases on
t_k +- tau_k.  If |t_k - t_(k+1)| + d_(k+1) < tau_k, both pieces give the same crossing on their common face.
usage: python same_return.py DIRECTORY_WITH_region.cpp EXAMPLE
"""
import os
import shutil
import subprocess
import sys
import tempfile

src, ex = sys.argv[1], sys.argv[2]
with tempfile.TemporaryDirectory() as d:
    for f in ("region.py", "flow.py", "tube1.json", "tube2.json"):
        shutil.copy(os.path.join(src, f), d)
    s = open(os.path.join(src, "region.cpp")).read()
    a = "S.startVar(); S.propagate(guess(S.m, 0.02)); V6 sw; I T; S.toSection(sw, T);"
    assert s.count(a) == 1
    s = s.replace(a, "S.startVar(); double t00 = guess(S.m, 0.02); S.propagate(t00); V6 sw; I T; S.toSection(sw, T);"
                  " { double g = mag(S.box()[5]); I f6 = rhs(sw)[5]; static std::mutex mm; std::lock_guard<std::mutex> gg(mm);"
                  ' printf("W %.17g %.17g %.6e %.6e %.4f\\n", ua, t00, T.hi(), (I(g) / I(f6.lo())).hi(), f6.lo()); }')
    s = s.replace("double tau = 1.2 * g", "double tau = 4.0 * g", 1)
    open(os.path.join(d, "region.cpp"), "w").write(s)
    subprocess.run("g++ -O3 -std=c++17 -frounding-math -ffp-contract=off -pthread region.cpp -o region".split(), cwd=d, check=True)
    out = subprocess.run([sys.executable, "region.py", ex, "dp", "400", ".3", ".3", ".3", ".3"], cwd=d, text=True, capture_output=True,
                         env=dict(os.environ, TUBE=".96 1.04 .001 " + "1e-5 " * 8, DEGREE="4")).stdout.splitlines()
L = sorted(tuple(map(float, l.split()[1:])) for l in out if l.startswith("W"))
ok = len(L) == 400 and all(abs(p[1] - q[1]) + q[3] + 1e-14 < p[2] for p, q in zip(L, L[1:]))
print("example", ex, "|", next(l for l in out if l.startswith("contraction")))
print(f"  {len(L)} pieces: smallest tau {min(x[2] for x in L):.2e}, largest crossing offset {max(x[3] for x in L):.2e}, "
      f"largest |t_k - t_(k+1)| {max(abs(p[1] - q[1]) for p, q in zip(L, L[1:])):.2e}, smallest I3'/I3* {min(x[4] for x in L):.2f}")
print("  same crossing on every common face:", ok)
