"""Cases named by the reviewer of this report (another session), recomputed with core.py.
usage: review.py contrast | profiles | stages | rsv | boost"""
import sys
from core import *
import contacts as ct

age = np.arange(85)


def show(tag, m, C, R0, sus=None, inf=None):
    o = analyse(m, C, R0, sus, inf)
    z = o["z"] if o["z"] is not None else complex("nan")
    print(tag, "R0 %g" % R0, "growth %.4f frequency %.3f unstable %d %s ok %d cond %.0e"
          % (z.real, z.imag, o["unstable"], o["count_ok"], o["ok"], o["st"].cond), flush=True)


job = sys.argv[1]
phys = ct.polymod(physical=True)
if job == "contrast":                               # susceptibility x F at ages 0-1, infectiousness x F at ages 2-3
    def go(tag, C, imm, F, r, w=0):
        def bl(v):
            p = np.pad(np.log(v), w, mode="edge")
            return np.exp(np.convolve(p, np.ones(2 * w + 1) / (2 * w + 1), "valid"))
        m = models("SEIRS", 365 / 15, 1 / imm, e=365 / 8)
        show("%s immunity %g F=%g blur %d" % (tag, imm, F, 2 * w + 1 if w else 0), m, C, r,
             bl(np.where(age < 2, F, 1.)), bl(np.where((age == 2) | (age == 3), F, 1.)))
    for r in (1.5, 2, 2.43, 2.8, 3.5, 5, 8, 12):
        go("physical", phys, 30, 2, r)
    for r in (2.43, 3.5, 5):
        go("all", ct.polymod(), 30, 2, r)
    for r in (2.8,):
        for w in (1, 2):
            go("physical", phys, 30, 2, r, w)
    for F in (1.3, 1.4, 1.5):
        go("physical", phys, 130, F, 4)
    for F, r in ((1.3, 3.5), (1.4, 3.5), (1.4, 3), (1.5, 3), (1.6, 2.43), (1.65, 2.43)):
        go("physical", phys, 130, F, r)
    for F in (1.5, 1.6, 1.7):
        for r in (2.43, 3, 3.5):
            go("physical", phys, 30, F, r)
    for c in ("United-Kingdom", "Germany", "Japan"):
        go(c, ct.mistry(c), 30, 2, 2.8)
elif job == "profiles":                             # free profiles found by the reviewer's own search, 130 y
    lo = [0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 40]
    step = lambda v: np.array(v, float)[np.searchsorted(lo, age, side="right") - 1]
    A = ([1.2, 1.2, 1.2, 1.2, 1, 1, 1, 1.1, 1, 1.2, 1.1], [1, 1, 1, 1, 1, 1.2, 1.2, 1, 1.2, 1.1, 1.2])
    B = ([1.3, 1.3, 1.2, 1.1, 1.3, 1.2, 1, 1.2, 1, 1.3, 1], [1, 1, 1, 1, 1.3, 1.3, 1.2, 1, 1.3, 1, 1.1])
    C = ([1.5, 1.5, 1.5, 1.5, 1.1, 1, 1, 1.5, 1.2, 1.2, 1.5], [1, 1, 1.3, 1.1, 1.1, 1.5, 1.1, 1, 1.5, 1.3, 1.5])
    D = ([1.5, 1.5, 1, 1, 1, 1.2, 1, 1, 1, 1, 1], [1.1, 1, 1.1, 1.5, 1.5, 1, 1.5, 1, 1, 1, 1])
    m = models("SEIRS", 365 / 15, 1 / 130, e=365 / 8)
    for name, (s, i), r in (("A F=1.2", A, 1.98), ("B F=1.3", B, 2.43), ("C F=1.5", C, 1.98)):
        for width in (2, 1):
            show("%s DE all contacts width %d" % (name, width), m, ct.polymod("DE", width=width), r, step(s), step(i))
    show("D F=1.5 physical", m, phys, 2.43, step(D[0]), step(D[1]))
elif job == "stages":
    for width in (1, 2):
        C = ct.polymod("DE", physical=True, width=width)
        for ni, nr in ((1, 1), (4, 1), (1, 2), (4, 2)):
            m = models("STAGES", 365 / 15.5, 1 / 152, e=365 / 5.64, ni=ni, nr=nr)
            show("DE physical width %d, 15.5 d, 152 y, %d infectious and %d immune stages" % (width, ni, nr), m, C, 2.2)
elif job == "rsv":
    s = np.where(age < 2, 1, .65)
    for nr in (1, 2, 4, 6, 7, 8, 10):
        show("RSV 7 d, latency 2.5 d, 230 d in %d stages" % nr,
             models("STAGES", 365 / 7, 365 / 230, e=365 / 2.5, ni=1, nr=nr), ct.polymod(), 1.8, s, s)
elif job == "boost":
    for r in (1.98, 2.2, 2.4, 3, 12):
        show("DE width 2, 25.9 d, 34 y, 6.6", models("SIRWS", 365 / 25.9, 1 / 34, nu=6.6), ct.polymod("DE", width=2), r)
    p = ct.ages("United-Kingdom")
    hom = np.outer(np.ones(85), 365 * 13 * p / p.sum())
    m = models("SIRWS", 365 / 19.65, 1 / 17.15, nu=5.5)
    for r in (12.4, 16):
        show("everybody alike, 19.65 d, 17.15 y, 5.5", m, hom, r)
    show("same rates, POLYMOD", m, ct.polymod(), 12.4)
    m = models("SIRWS", 365 / 19.6471, 1 / 17.0112, nu=4.8592)
    for w in (1, 2, 5):
        show("section 4 case, classes below 20 y of width %d" % w, m, ct.polymod(width=w), 4.3933)
