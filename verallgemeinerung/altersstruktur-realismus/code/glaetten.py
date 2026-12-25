"""How sharp must the age changes be?  Log-rates of the examples are smoothed over age (Gaussian, sd in years)."""
import numpy as np
from scipy.ndimage import gaussian_filter1d
from beispiele import EX
from kohorte import curve
for name, (Ls, *r) in EX.items():
    T = sum(Ls); da = .05; n = int(round(T/da)); mid = (np.arange(n)+.5)*da
    k = np.minimum(np.searchsorted(np.cumsum(Ls), mid), len(Ls)-1); X = [np.log(np.array(x, float)[k]) for x in r]
    for sd in (0, .05, .1, .2, .3, .5, 1., 2.):
        R = [np.exp(gaussian_filter1d(x, sd/da, mode='nearest')) if sd else np.exp(x) for x in X]
        c = curve(np.geomspace(.03, 60, 60), np.full(n, da), *R, np.ones(n)); p0 = curve([1e-9], np.full(n, da), *R, np.ones(n))[0, 0]
        el = c[:, 1]/c[:, 0]; print(f'{name:28s} sd={sd:4.2f} y  max R={np.max(el/(1-c[:,0]/p0)):7.3f}  rising: {bool((el>0).any())}', flush=True)
