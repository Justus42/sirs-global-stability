"""Does a lasting wave coexist with a stable steady state?  Direct simulation (simulate.py) from an
outbreak in a fully susceptible population, 200 years, no seasonality.  Repeat infections count as fully infectious.
usage: outbreak.py SET SEED COUNT        random points of the ranges
       outbreak.py boost-grid R0         boosted immunity, shortest rates, boosting 2, 5, 12, 40"""
import sys
from core import *
import contacts as ct
import simulate as sim
from ranges import BOX, build, point

rng = np.random.default_rng([77, int(float(sys.argv[2]))])


def run(tag, C, m, p, sus, inf, lat, nu):
    o = analyse(m, C, p["R0"], sus, inf)
    dt = 1 / 100 if p["dur"] > 12 else 1 / 200
    s, x = sim.longrun(o["K"], p["dur"] / 365, p["imm"], lat, dt=dt, years=200, last=25, nu=nu)
    print(tag, {k: round(v, 3) for k, v in p.items()}, "unstable %d" % o["unstable"], "growth %.4f" % o["z"].real,
          "| swing (max-min)/mean at 100 y %.1e, at 200 y %.1e" % tuple(s), flush=True)


if sys.argv[1] == "boost-grid":
    for nu in (2, 5, 12, 40):
        p = dict(dur=19.6, imm=17, R0=float(sys.argv[2]), nu=nu)
        m, sus, inf = build("pertussis-boost", p)
        run("polymod", ct.polymod(), m, p, sus, inf, None, nu)
else:
    name = sys.argv[1]
    for _ in range(int(sys.argv[3])):
        k = rng.integers(3)
        c = rng.choice(ct.countries())
        C = ct.polymod() if k == 0 else ct.polymod(physical=True) if k == 1 else ct.mistry(c)
        p = point(name, rng.uniform(size=len(BOX[name])))
        if "eta" in p:
            p["eta"] = 1.0
        m, sus, inf = build(name, p)
        run(("polymod", "physical", c)[k], C, m, p, sus, inf, p["lat"] / 365 if "lat" in p else None, p.get("nu"))
