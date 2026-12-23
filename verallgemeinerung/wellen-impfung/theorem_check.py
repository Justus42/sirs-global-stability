"""Random attempt to break the two conjectured statements for vaccination type A.
S1 (one city): 1 + Re P^(iw) > 0 for all w  =>  never waves, whatever p, P_v, R0.
S2 (network):  the same in every city and 1 + p_i Re Pv_i^(iw) > 0  =>  never waves.
Positive control: the same generators without the hypothesis must find waves."""
import sys
from multiprocessing import Pool
import numpy as np
from model import *

def minre(G, k, p=1.0):
    return (1 + p * surv(1j * np.linspace(1e-3, 80 / G, 4000), G, k).real).min()

def equilibrium(W, p, G, Gv):
    y = np.full(len(p), .9)
    for _ in range(200000):
        f = W @ y
        new = f / (1 + p * Gv + (1 + G) * f)
        if abs(new - y).max() < 1e-15: break
        y = new
    return 1 / (1 + p * Gv + (1 + G) * f), new, f

def unstable_net(W, p, G, k, Gv, kv):
    """W[i,j] transmission rate j -> i; all vectors per city; -1 if no endemic state"""
    n = len(p)
    if abs(np.linalg.eigvals(W / (1 + p * Gv)[:, None])).max() <= 1 + 1e-3: return -1
    x, y, f = equilibrium(W, p, G, Gv)
    w = np.unique(np.concatenate([grid(g, 1200) for g in (min(G.min(), Gv.min()), max(G.max(), Gv.max()))]))
    z = 1j * w
    M = np.zeros((len(z), n, n), complex) - x[:, None] * W
    for i in range(n):
        M[:, i, i] += z + 1 + f[i] * (1 + surv(z, G[i], k[i])) / (1 + p[i] * surv(z, Gv[i], kv[i]))
    h = np.linalg.det(M / (z + 1)[:, None, None])
    return int(round(-np.angle(h[1:] / h[:-1]).sum() / np.pi))

def one(seed):
    r = np.random.default_rng(seed); out = [0, 0, 0, 0]
    for _ in range(250):
        G = 10**r.uniform(.3, 3); k = 10**r.uniform(0, 1.7); Gv = 10**r.uniform(.3, 3); kv = 10**r.uniform(0, 3)
        p = 10**r.uniform(-2, 2) / Gv; R0 = 1 + p * Gv + 10**r.uniform(-3, 2)
        hyp = minre(G, k) > 1e-3; u = unstable(R0, G, k, p, Gv, kv) > 0
        out[0 if hyp else 2] += 1; out[1 if hyp else 3] += u
    return out

def net(seed):
    r = np.random.default_rng(10**6 + seed); out = [0, 0, 0, 0]
    for _ in range(25):
        n = r.integers(2, 4)
        G = 10**r.uniform(.5, 2.7, n); k = 10**r.uniform(0, 1.3, n); Gv = 10**r.uniform(.5, 2.7, n); kv = 10**r.uniform(0, 2, n)
        p = 10**r.uniform(-2, 1, n) / Gv; W = 10**r.uniform(-4, 1.5, (n, n))
        hyp = all(minre(G[i], k[i]) > 1e-3 and minre(Gv[i], kv[i], p[i]) > 1e-3 for i in range(n))
        u = unstable_net(W, p, G, k, Gv, kv)
        if u < 0: continue
        out[0 if hyp else 2] += 1; out[1 if hyp else 3] += u > 0
    return out

if __name__ == "__main__":
    with Pool(4) as P:
        a = np.sum(P.map(one, range(80)), 0); b = np.sum(P.map(net, range(120)), 0)
    print("one city : hypothesis holds", a[0], "cases, waves", a[1], "| hypothesis fails", a[2], "cases, waves", a[3])
    print("networks : hypothesis holds", b[0], "cases, waves", b[1], "| hypothesis fails", b[2], "cases, waves", b[3])
