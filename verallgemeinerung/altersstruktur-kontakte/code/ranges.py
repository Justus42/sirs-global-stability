"""Parameter ranges and models of the scans; sources: ../BERICHT.md, section 2."""
import numpy as np
from core import models

ages = np.arange(85)
# name: {parameter: (low, high, scale)}; scale 0: linear, 1: logarithmic, 2: logarithmic in x - 1
BOX = {
    "rsv-seirs": dict(lat=(2, 6, 0), dur=(7, 12, 0), imm=(148 / 365, 230 / 365, 0), R0=(1.2, 3, 0), s=(.5, .8, 0), i=(.5, .8, 0)),
    "rsv-partial": dict(dur=(7, 13, 0), R0=(6, 12, 0), m=(12, 20, 0), s1=(.6, .9, 0), s2=(.45, .75, 0), s3=(.25, .55, 0),
                        r2=(.5, 1, 0), r3=(.25, 1, 0)),
    "pertussis": dict(lat=(5.6, 10.4, 0), dur=(15, 29, 0), imm=(7, 192, 1), R0=(1.98, 19, 1), eta=(.5, 1, 0)),
    "pertussis-boost": dict(dur=(19.6, 29.4, 0), imm=(17, 66, 1), R0=(1.98, 19, 1), nu=(.66, 69, 1)),
    "box": dict(dur=(2, 40, 1), imm=(.3, 200, 1), R0=(1.05, 20, 2)),       # far beyond both diseases, SIRS
}


def point(name, t):
    """parameters at position t in [0,1]^k of the box"""
    p = {}
    for (k, (lo, hi, sc)), u in zip(BOX[name].items(), t):
        o = 1 if sc == 2 else 0
        p[k] = float(o + (lo - o) * ((hi - o) / (lo - o)) ** u) if sc else float(lo + (hi - lo) * u)
    return p


def build(name, p):
    """model, susceptibility and infectiousness by age"""
    sus = inf = np.ones(85)
    if name == "rsv-seirs":        # full but short immunity
        m = models("SEIRS", 365 / p["dur"], 1 / p["imm"], e=365 / p["lat"])
        sus, inf = np.where(ages < 2, 1, p["s"]), np.where(ages < 2, 1, p["i"])
    elif name == "rsv-partial":    # lifelong partial immunity
        m = models("RSV", 0, 0, m=52 / p["m"], gs=(365 / p["dur"], 521 / p["dur"], 730 / p["dur"]),
                   ss=(p["s1"], p["s2"], p["s3"]), rho=(p["r2"], p["r3"]))
    elif name == "pertussis":
        m = models("TWO", 365 / p["dur"], 1 / p["imm"], e=365 / p["lat"], eta=p["eta"])
    elif name == "pertussis-boost":  # boosting of waning immunity
        m = models("SIRWS", 365 / p["dur"], 1 / p["imm"], nu=p["nu"])
    else:
        m = models("SIRS", 365 / p["dur"], 1 / p["imm"])
    return m, sus, inf
