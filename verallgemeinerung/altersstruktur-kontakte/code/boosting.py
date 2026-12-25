"""The unstable corner found by worst.py when waning immunity is boosted by exposure.
usage: boosting.py verify | wave | r0 | boot SEED | mixing | long | two"""
import sys
from core import *
import contacts as ct
import simulate as sim

DUR, IMM, R0, NU = 19.6471, 17.0112, 4.3933, 4.8592
job = sys.argv[1]


def model(dur=DUR, imm=IMM, nu=NU):
    return models("SIRWS", 365 / dur, 1 / imm, nu=nu)


def show(tag, o):
    z = o["z"] if o["z"] is not None else complex("nan")
    print(tag, "growth rate %.4f frequency %.4f unstable %d %s" % (z.real, z.imag, o["unstable"], o["count_ok"]), flush=True)


if job == "verify":                                   # second program: growth rate, then the lasting wave
    o = analyse(model(), ct.polymod(), R0)
    show("eigenvalue", o)
    for dt in (1 / 100, 1 / 200):
        print("simulated dt=1/%d: growth %.4f frequency %.4f shift %.0e swing %.0e" % (
            1 / dt, *sim.growth(o["K"], o["lam"], DUR / 365, IMM, nu=NU, dt=dt, wait=30, years_fit=15)), flush=True)
elif job == "wave":
    o = analyse(model(), ct.polymod(), R0)
    for seed in (1e-4, 1e-2):
        s, x = sim.longrun(o["K"], DUR / 365, IMM, nu=NU, years=600, seed=seed)
        tail = x[-10000:]
        up = np.flatnonzero((tail[1:] > tail.mean()) & (tail[:-1] <= tail.mean()))
        print("from an outbreak (%g): swing %.3f at 300 y, %.3f at 600 y; period %.2f y; peak/mean %.2f trough/mean %.2f"
              % (seed, *s, np.diff(up).mean() / 100, tail.max() / tail.mean(), tail.min() / tail.mean()), flush=True)
elif job == "r0":                                     # best corner of the rates, R0 and boosting varied
    C = ct.polymod()
    for r in (2, 3, 4.4, 6, 8, 12, 16, 19):
        best = max((analyse(model(19.6, 17, nu), C, r, count=False)["z"].real, nu) for nu in (1, 2, 3, 5, 8, 12, 20))
        print("R0 %g: largest growth rate %.4f at boosting %g" % (r, *best), flush=True)
elif job == "boot":                                   # sampling error of the contact survey
    rng = np.random.default_rng(int(sys.argv[2]))
    for phys in (False, True):
        v = [analyse(model(), ct.polymod(physical=phys, rng=rng), R0)["unstable"] for _ in range(25)]
        print("physical contacts" if phys else "all contacts", "unstable in", sum(x > 0 for x in v), "of", len(v), flush=True)
elif job == "mixing":                                 # is it the age pattern or the boosting?
    p = ct.ages("United-Kingdom")
    show("everybody meets everybody", analyse(model(), np.outer(np.ones(85), 365 * 13 * p / p.sum()), R0))
    show("without boosting", analyse(model(nu=0), ct.polymod(), R0))
    for c in ("GB", "DE", "FI", "IT", "LU"):
        show("POLYMOD " + c, analyse(model(), ct.polymod(c, width=2), R0))
    for c in ("United-Kingdom", "Germany", "Japan", "Italy", "Finland"):
        show("Mistry " + c, analyse(model(), ct.mistry(c), R0))
elif job == "long":                                   # slow cases of outbreak.py followed for 1000 years
    for r, nu in ((6, 5), (6, 12), (3, 40), (4.4, 2)):
        o = analyse(model(19.6, 17, nu), ct.polymod(), r)
        s, x = sim.longrun(o["K"], 19.6 / 365, 17, nu=nu, years=1000)
        print("R0 %g boosting %g growth %.4f: swing" % (r, nu, o["z"].real),
              " ".join("%.1e at %d y" % (np.ptp(x[t * 100 - 3000:t * 100]) / x.mean(), t) for t in (200, 400, 600, 800, 1000)), flush=True)
elif job == "two":                                    # R0 6: stable steady state next to a lasting wave?  Finer time step
    o = analyse(model(19.6, 17, 5), ct.polymod(), 6)
    show("R0 6 boosting 5: eigenvalue", o)
    print("small disturbance, dt=1/200: growth %.4f frequency %.4f shift %.0e swing %.0e" % sim.growth(
        o["K"], o["lam"], 19.6 / 365, 17, nu=5, wait=30, years_fit=15), flush=True)
    s, _ = sim.longrun(o["K"], 19.6 / 365, 17, nu=5, years=600, dt=1 / 200)
    print("from an outbreak, dt=1/200: swing %.2f at 300 y, %.2f at 600 y" % tuple(s), flush=True)
