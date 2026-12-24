"""Random and enumerative searches behind the counts quoted in the text (float, only hints).
Same seeds and draws as in the original interactive session.
a) Two cities, all rates free: equilibria that are unstable without immunity, how many are stable with immunity?
b) Two cities, all recovery rates 1, one common waning rate: random draws of relative quantities (not of networks),
   how many have an oscillatory instability? One million draws for each sign of the constant term, i.e. for
   equilibria that are stable (first line) and unstable (second line) without immunity.
c) Three cities, integers 0..6, T = 100, symmetric under swapping cities 1 and 2 together with the variants:
   does any of the 6000 simplest unstable candidates oscillate, is stable without immunity and allows invasion?"""
import itertools
from fractions import Fraction as Fr
from math import gcd
import numpy as np
from modell import coexist2, jac, jac_sis, rho, single, tilde
from suche import J6

def a():
    rng = np.random.default_rng(1); rng.random(560000)     # numbers used by the positive controls before this search
    n = stable = unstable = unstable_sis = stabilised = 0
    for _ in range(40):
        K = 100000; W = 10**rng.uniform(-2, 2, (K, 2, 2)); M = W*10**rng.uniform(-1, 1, (K, 2, 2))
        g1 = 10**rng.uniform(-1, 1, (K, 2)); g2 = g1*10**rng.uniform(-1, 1, (K, 2))
        d1 = g1*10**rng.uniform(-4, 1, (K, 2)); d2 = g2*10**rng.uniform(-4, 1, (K, 2))
        for X, g in ((W, g1), (M, g2)): X *= ((1+10**rng.uniform(-2, 2, K))/rho(X/g[:, :, None]))[:, None, None]
        A, D1 = tilde(W, g1, d1); B, D2 = tilde(M, g2, d2); i, U, V, x = coexist2(A, B); o = np.ones_like(U)
        sis = np.linalg.eigvals(jac_sis(A[i], B[i], o, o, U, V, x)).real.max(-1)
        J = jac(W[i], M[i], g1[i], g2[i], d1[i], d2[i], U*D1[i], V*D2[i], x); sc = abs(J).max((1, 2)); m = np.linalg.eigvals(J).real.max(-1)
        n += len(i); stable += (sis < -1e-9).sum(); unstable += ((sis < -1e-9) & (m > 1e-11*sc)).sum()
        unstable_sis += (sis > 1e-9).sum(); stabilised += ((sis > 1e-9) & (m < -1e-12*sc)).sum()
    print('a) equilibria', n, '| stable without immunity', stable, 'of these unstable with immunity', unstable,
          '| unstable without immunity', unstable_sis, 'of these stable with immunity', stabilised)

def b():
    rng = np.random.default_rng(4)
    for name, sign in (('stable', 1), ('unstable', -1)):
        Z = rng.uniform([-4]*4+[-5]*4+[-5], [4]*4+[3]*4+[0], (1000000, 9)); hits = 0
        for z in np.array_split(Z, 10):
            p, q, al, be = 10**z[:, :2], 10**z[:, 2:4], 1/(1+10**-z[:, 4:6]), 1/(1+10**-z[:, 6:8])
            J = J6(p, q, al, be, 10**z[:, 8])   # d as a vector: one waning rate per draw
            e = np.linalg.eigvals(J); c = np.where(abs(e.imag) > 1e-7*abs(e), e.real/abs(e), -1).max(1)
            s = (p[:, 0]*q[:, 1]-p[:, 1]*q[:, 0])*(al[:, 1]*be[:, 0]-al[:, 0]*be[:, 1])*sign > 0
            hits += (s & (c > 1e-9)).sum()
        print('b) 1000000 draws,', name, 'without immunity and oscillatory instability with immunity:', hits)

def c(T=100., mx=6):
    def rows(N, vec): return [w for w in itertools.product(range(mx+1), repeat=3) if sum(p*q for p, q in zip(w, vec)) == N]
    cand = []
    for p, q, r in itertools.product(range(1, 7), repeat=3):
        if gcd(gcd(p, q), r) > 1: continue
        g = gcd(p, q)
        for N in range(g+1, 12*g+1):
            r1 = Fr(N, g); y = 1-(1-1/r1)*Fr(2*r, p+q)
            if not 0 < y < 1 or (r/y).denominator != 1: continue
            for w in itertools.product(rows(int(p*r1), (p, q, r)), rows(int(q*r1), (p, q, r)), rows(int(r/y), (p, q, r))):
                cand.append((w, (p, q, r), (float(r1), float(r1), float(1/y))))
    W, S, R = (np.array([z[k] for z in cand], float) for k in range(3)); P = [1, 0, 2]
    ok = (np.linalg.matrix_power((W > 0)+np.eye(3), 2) > 0).all((1, 2)); W, S, R = W[ok], S[ok], R[ok]; M = W[:, P][:, :, P]
    x = 1/R; U = S*((1-x[:, 0])/(S[:, 0]+S[:, 1]))[:, None]; V = U[:, P]; o = np.ones_like(x)
    E = np.concatenate([np.linalg.eigvals(jac(W[i], M[i], o[i], o[i], o[i]/T, o[i]/T, U[i]/(1+T), V[i]/(1+T), x[i]))
                        for i in np.array_split(np.arange(len(W)), 10)])
    H = np.where(E.real.max(1) > 1e-6)[0]; H = H[np.argsort(W[H].max((1, 2))*10+W[H].sum((1, 2)))]; total = len(H); H = H[:6000]
    lead = E[H][np.arange(len(H)), E[H].real.argmax(1)]; osc = abs(lead.imag) > 1e-6
    sis = np.linalg.eigvals(jac_sis(W[H], M[H], o[H], o[H], U[H], V[H], x[H])).real.max(1) < -1e-6
    both = H[osc & sis]; inv = [rho((1-single(W[[k]], 20000))[:, :, None]*M[[k]])[0] > 1 for k in both]
    print('c) irreducible candidates', len(W), '| unstable', total, '| simplest', len(H), ': oscillatory', osc.sum(),
          '| oscillatory and stable without immunity', len(both), '| and invasion possible', sum(inv))

if __name__ == '__main__': a(); b(); c()
