"""Compare simulate.py (direct simulation) with the eigenvalues from core.py."""
import re
import sys
from core import *
import contacts as ct
import simulate as sim
import distance as ds


def compare(tag, K, lam, z, dur, imm, lat=None, h=1.0, dts=(1 / 200, 1 / 400), **k):
    r = [sim.growth(K, lam, dur, imm, lat, dt, h, **k) for dt in dts]
    print(tag, "eigenvalue %.4f %.4fi" % (z.real, z.imag), "| simulated",
          "; ".join("dt=1/%d: %.4f %.4fi (shift %.0e, swing %.0e)" % (round(1 / dt), *v) for dt, v in zip(dts, r)), flush=True)


def m10():
    a = (np.arange(150) + .5) / 2
    k = np.searchsorted(np.cumsum([2, 2, 71]), a)
    b, H = np.array([4., 3, 1])[k], np.array([1., 4, 1])[k]
    st = Steady(models("SIRS", 52, .1), .03 * b, h=.5)
    K = np.outer(b, H)
    K *= .03 / (K @ st.P / b)[0]
    compare("known example M10", K, .03 * b, 0.059746573803 + 1.639978928800j, 1 / 52, 10, h=.5)


def contrast(mat, dis, F):
    """a case found by distance.py"""
    line = [l for l in open("results/distance/%s-%s.txt" % (mat, dis)) if "F=%s " % F in l][0]
    v = [eval(s) for s in re.findall(r"\[.*?\]", line)]
    R0 = float(re.search(r"R0=(\S+)", line)[1])
    base = dis.partition("~")[0].partition("@")[0]
    kind, dur, imm = ds.D[base]
    C, m = ds.matrix(mat), ds.model(base)
    lat = None if kind == "SIRS" else (2 if base == "r" else 8) / 365
    o = analyse(m, C, R0, np.array(v[0])[ds.CLS], np.array(v[1])[ds.CLS])
    compare("%s %s F=%s" % (mat, dis, F), o["K"], o["lam"], o["z"], dur / 365, imm, lat)


def published(tag, C, kind, dur, imm, R0, lat=None, sus=None, inf=None, years=300, **k):
    m = models(kind, 365 / dur, 1 / imm, e=None if lat is None else 365 / lat)
    o = analyse(m, C, R0, sus, inf)
    l = None if lat is None else lat / 365
    compare(tag, o["K"], o["lam"], o["z"], dur / 365, imm, l, **k)
    s, _ = sim.longrun(o["K"], dur / 365, imm, l, years=years)
    print("   from an outbreak: relative swing %.1e at half time, %.1e at the end (%d years)" % (*s, years), flush=True)


if __name__ == "__main__":
    job = sys.argv[1]
    if job == "known":
        m10()
    elif job == "contrast":
        contrast(*sys.argv[2:5])
    else:
        C = ct.mistry(sys.argv[2]) if len(sys.argv) > 2 else ct.polymod()
        young = np.arange(85) < 2
        s = np.where(young, 1, .65)
        if job == "rsv":
            published("RSV", C, "SEIRS", 10, 160 / 365, 1.5, 4, s, s, years=60, wait=.5, years_fit=2, kick=1e-2)
        elif job == "pertussis30":
            published("pertussis 30 y", C, "SEIRS", 15, 30, 13, 8, wait=5)
        elif job == "pertussis100":
            published("pertussis 100 y", C, "SEIRS", 15, 100, 2.43, 8, years=600)
