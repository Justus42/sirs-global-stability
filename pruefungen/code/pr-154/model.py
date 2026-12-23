"""Rates of the 300-pair ring (typed from BERICHT.md section 2) and the normalised model.

In one city, with p = x/x*, v = y/y*, u = z/z*, phi = v of the previous city:
  p' = A(1-p) - F(p phi - 1) + B(u - 1),   v' = r(p phi - v),   u' = e(v - u).
"""
from mpmath import mp, mpf, findroot
mp.dps = 60
N_PAIRS = 300
KEYS = ("muS", "gamma", "muI", "delta", "muR", "W")
M = dict(zip(KEYS, map(mpf, ("14000", "5400", "0.001", "18000", "0.0033", "1.5e13"))))
C = dict(zip(KEYS, map(mpf, ("0.00039", "27", "1700", "3.5", "220", "0.0022"))))


def derived(c):
    r, e = c["gamma"] + c["muI"], c["delta"] + c["muR"]
    L = c["gamma"] * c["muR"] + c["delta"] * c["muI"] + c["muI"] * c["muR"]   # = re - gamma delta
    return r, e, L


def equilibrium(M=M, C=C):
    """Closed form: y as a function of the pressure F is F x/r with x = 1/(1 + F L/(r e muS))."""
    out = {}
    (rM, eM, LM), (rC, eC, LC) = derived(M), derived(C)
    kM, kC = LM / (rM * eM * M["muS"]), LC / (rC * eC * C["muS"])
    R0sq = M["W"] * C["W"] / (rM * rC)
    # F_M = W_M F_C/(r_C(1+k_C F_C)),  F_C = W_C F_M/(r_M(1+k_M F_M))
    aM, aC = M["W"] / rC, C["W"] / rM
    FM = (aM * aC - 1) / (kM + kC * aC)
    FC = aC * FM / (1 + kM * FM)
    for name, c, F, k, r, e in (("M", M, FM, kM, rM, eM), ("C", C, FC, kC, rC, eC)):
        x = 1 / (1 + k * F)
        y = F * x / r
        z = c["gamma"] * y / e
        out[name] = dict(x=x, y=y, z=z, A=c["muS"], F=F, B=c["delta"] * z / x, r=r, e=e)
    return R0sq, out


def write_params(path, M=M, C=C, n=N_PAIRS):
    _, eq = equilibrium(M, C)
    with open(path, "w") as f:
        f.write(f"{n}\n")
        for k in "MC":
            f.write(" ".join(mp.nstr(eq[k][q], 40) for q in "AFBre") + "\n")
