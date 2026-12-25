"""Width of the window with several equilibria: fold values of Phi, R0 range, levels.
R0 window (direct transmission): Phi(0)/Phi_max2 < R0 < Phi(0)/Phi_min."""
import numpy as np
from kohorte import curve, refine
def window(Ls, b, g, w, h, mu=0., J=None, n=300):
    da, (B, G, W, H) = refine(Ls, (b, g, w, h), n); a = np.cumsum(da)-da/2; l = np.exp(-mu*a)
    J = np.geomspace(1e-4, 1e4, 1200) if J is None else J
    c = curve(J, da, B, G, W, H, l); p0 = curve([1e-9], da, B, G, W, H, l)[0, 0]
    up = c[:, 1] > 0
    if not up.any(): return None
    i = np.where(up)[0]; lo, hi = c[i[0], 0], c[i[-1]+1, 0]
    return dict(R0=(p0/hi, p0/lo), J_fold=(J[i[0]], J[i[-1]+1]), J=J, Phi=c[:, 0]/p0)
