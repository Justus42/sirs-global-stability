"""Satz 2 (rare movement): do its hypotheses imply (A) and (b)? Infection only at home, same gamma = 1 and delta everywhere.
The equilibrium is prescribed and beta follows. Networks are kept if they meet the hypotheses; many sit close to the limit."""
import sys, numpy as np
from time import time
rng = np.random.default_rng(int(sys.argv[1])); t0 = time(); kept = close = 0; minA = minb = 99.; bnd = [9., 9.]; bad = 0
while time()-t0 < 25:
    n = int(rng.integers(2, 7)); B = 4000; I = np.eye(n); D = lambda v: v[:, :, None]*I
    d = np.exp(rng.uniform(np.log(1e-4), np.log(1/20), (B, 1))); mu = rng.uniform(0, 1, (B, 1)); mu *= rng.choice([.2, 1])
    P = rng.exponential(size=(B, n, n))**3*(rng.random((B, n, n)) < .6)*(1-I); s = P.sum(2)
    P = P*(d*mu/(s.max(1, keepdims=True)+1e-300))[:, :, None]; P = P-D(P.sum(2)); m = d*mu
    # equilibrium: choose x freely (that fixes beta), J from x' = 0
    hi = np.exp(rng.uniform(0, 4, (B, 1))); x = 1/(1+rng.uniform(0, 1, (B, n))*hi)
    dd = d*np.ones((B, n))
    # y+z = q:  gamma y = (delta - P) z  ->  (1 + delta - P) z = q
    z = np.linalg.solve(D(1+dd)-P, (1-x)[..., None])[..., 0]; y = 1-x-z
    J = y-np.einsum('bij,bj->bi', P, y); ok = (y.min(1) > 0) & (z.min(1) > 0) & (J.min(1) > 0) & (s.sum(1) > 0)
    with np.errstate(all='ignore'): b = J/(x*y); rho = (b/(1+m)).min(1)
    M = mu[:, 0]; ok &= (rho > 1+M) & ((rho-1-M)**2 >= 1.1*M*(rho+M))
    if not ok.any(): continue
    y, z, x, b, P, d, m, rho, M = [q[ok] for q in (y, z, x, b, P, d, m, rho, M)]; I2 = np.eye(n)
    A = x[:, :, None]*b[:, :, None]*I2-I2+P; c = np.abs(np.linalg.svd(A.swapaxes(1, 2))[2][:, -1, :]); keep = c.min(1) > 1e-9*c.max(1)          # P must connect all cities
    if not keep.any(): continue
    y, z, x, b, P, d, m, rho, M, c = [q[keep] for q in (y, z, x, b, P, d, m, rho, M, c)]; ck = c*z
    a_ = (b*(1-z)).min(1); b_ = (1+d[:, 0])-(np.einsum('bi,bij->bj', ck, P)/ck).max(1)
    low = (d-(d+m)/rho[:, None])/(1+d+m); bnd[0] = min(bnd[0], (y.min(1)/low[:, 0]).min()); bnd[1] = min(bnd[1], ((d+m/rho[:, None])/(1+d)/y.max(1, keepdims=True)).min())
    kept += len(y); close += int(((rho-1-M)**2 < 1.3*M*(rho+M)).sum()); minA = min(minA, a_.min()); minb = min(minb, b_.min()); bad += int(((a_ < 1) | (b_ < 0)).sum())
print(f"{kept} networks meet the hypotheses ({close} close to the limit); smallest beta(1-z*) = {minA:.4f} (needed 1), smallest slack in (b) = {minb:.4f} (needed 0), violations {bad}")
print(f"bounds used in the proof: y_i*/lower bound >= {bnd[0]:.3f}, upper bound/y_max >= {bnd[1]:.3f} (both must be >= 1)")
