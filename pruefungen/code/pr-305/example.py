"""Reviewer's recomputation of the example with two rhythms (pull request 305, section C), from scratch.

1. equilibrium by Newton in 40 digits, Routh-Hurwitz test of the exact 7x7 linearization at that point
2. far start integrated from time 0 (not from a state of the author's program) with an implicit method (Radau) in log variables
3. fixed-step RK4 in log variables with three step sizes, very long run
4. periodic orbit by Newton shooting, Floquet multipliers
"""
import sys
import numpy as np, mpmath as mp
from numba import njit
from scipy.integrate import solve_ivp

mp.mp.dps = 40
A12, A21, G2, W1, W2 = "0.99", "0.11", "7.7", mp.mpf(1)/60, mp.mpf(1)/2500


def rhs_mp(x, B1, B2):
    S, I1, I2, J1, J2, R1, R2 = x
    P = 1-sum(x)
    a12, a21, g2 = mp.mpf(A12), mp.mpf(A21), mp.mpf(G2)
    F1, F2 = B1*(I1+J1), B2*(I2+J2)
    return [-(F1+F2)*S+W1*R1+W2*R2, F1*S-I1, F2*S-g2*I2, a21*F1*R2-J1, a12*F2*R1-g2*J2,
            I1-a12*F2*R1-W1*R1+W2*P, g2*I2-a21*F1*R2-W2*R2+W1*P]


def equilibrium(R02):
    B1, B2 = mp.mpf("2.2"), mp.mpf(R02)*mp.mpf(G2)
    x0 = [.4, 1.5e-3, 2.2e-5, 2e-4, 4.8e-6, .0886, .4954]
    x = mp.findroot(lambda *x: rhs_mp(x, B1, B2), x0, tol=1e-60, maxsteps=100)
    J = mp.matrix(7, 7)
    h = mp.mpf(10)**-15                     # right side is quadratic: central differences are exact up to rounding
    for j in range(7):
        p, m = list(x), list(x)
        p[j] += h; m[j] -= h
        fp, fm = rhs_mp(p, B1, B2), rhs_mp(m, B1, B2)
        for i in range(7):
            J[i, j] = (fp[i]-fm[i])/(2*h)
    # characteristic polynomial (Faddeev-LeVerrier) and Routh array
    c, M = [mp.mpf(1)], mp.eye(7)
    for k in range(1, 8):
        AM = J*M
        ck = -sum(AM[i, i] for i in range(7))/k
        c.append(ck)
        M = AM+ck*mp.eye(7)
    a, b = c[0::2], c[1::2]
    col = [a[0], b[0]]
    while len(col) < 8:
        n = [(b[0]*(a[i+1])-a[0]*(b[i+1] if i+1 < len(b) else 0))/b[0] for i in range(len(a)-1)]
        a, b = b, n
        col.append(b[0])
    ev = mp.eig(J, left=False, right=False)
    lead = max(ev, key=lambda z: mp.re(z))
    return x, [mp.nstr(v, 4) for v in col], mp.nstr(lead, 8)


a12, a21, g2, w1, w2 = .99, .11, 7.7, 1/60, 1/2500


@njit(cache=True)
def f(z, b1, b2, d):
    S, R1, R2, i1, i2, j1, j2 = z           # logs of the four infected classes, P from the total
    I1, I2, J1, J2 = np.exp(i1), np.exp(i2), np.exp(j1), np.exp(j2)
    P = 1-S-R1-R2-I1-I2-J1-J2
    F1, F2 = b1*(I1+J1), b2*(I2+J2)
    d[0] = -(F1+F2)*S+w1*R1+w2*R2
    d[1] = I1-a12*F2*R1-w1*R1+w2*P
    d[2] = g2*I2-a21*F1*R2-w2*R2+w1*P
    # ratios instead of quotients of tiny numbers: a strain may fall far below the smallest floating-point number
    d[3] = b1*(1+np.exp(j1-i1))*S-1
    d[4] = b2*(1+np.exp(j2-i2))*S-g2
    d[5] = b1*(1+np.exp(i1-j1))*a21*R2-1
    d[6] = b2*(1+np.exp(i2-j2))*a12*R1-g2


@njit(cache=True)
def rk4(z, b1, b2, h, n, late):
    k1, k2, k3, k4 = np.empty(7), np.empty(7), np.empty(7), np.empty(7)
    z = z.copy()
    lo, hi = np.full(2, 1e9), np.full(2, -1e9)
    for i in range(n):
        f(z, b1, b2, k1); f(z+h/2*k1, b1, b2, k2); f(z+h/2*k2, b1, b2, k3); f(z+h*k3, b1, b2, k4)
        z += h/6*(k1+2*k2+2*k3+k4)
        if n-i <= late:
            for s in range(2):
                y = z[3+s]+np.log(1+np.exp(z[5+s]-z[3+s]))
                lo[s] = min(lo[s], y); hi[s] = max(hi[s], y)
    return z, lo, hi


def F(z, b1, b2):
    d = np.empty(7)
    f(np.asarray(z, float), b1, b2, d)
    return d


FAR = np.array([.40, .15, .1, np.log(.1), np.log(.05), np.log(.05), np.log(.05)])


def part_equilibrium():
    for R in ("2.0", "2.05", "2.1"):
        x, col, lead = equilibrium(R)
        print(f"R02={R}: S={mp.nstr(x[0], 9)}, leading eigenvalue {lead}; Routh column {col}", flush=True)


def part_radau():
    b1, b2, far = 2.2, 2.05*7.7, FAR
    x = [float(v) for v in equilibrium("2.05")[0]]
    if len(sys.argv) > 2:                  # start at the equilibrium, strain 2 reduced to a tenth
        far = np.array([x[0], x[5], x[6], np.log(x[1]), np.log(x[2]/10), np.log(x[3]), np.log(x[4]/10)])
    s = solve_ivp(lambda t, z: F(z, b1, b2), (0, 12000), far, method="Radau", rtol=1e-8, atol=1e-9, max_step=1.0)
    t = s.t > 11500
    y = [np.logaddexp(s.y[3+k], s.y[5+k]) for k in (0, 1)]
    print(f"Radau, {'equilibrium with strain 2 at a tenth' if len(sys.argv) > 2 else 'far start of the author'}, time 0 to 12000: ok={s.success}, deepest log Y1, Y2 on the way {y[0].min():.1f} {y[1].min():.1f}, "
          f"late range Y1 {np.exp(y[0][t].min()):.4g}-{np.exp(y[0][t].max()):.4g}, "
          f"Y2 {np.exp(y[1][t].min()):.4g}-{np.exp(y[1][t].max()):.4g}", flush=True)


def part_rk4():
    b1, b2, far = 2.2, 2.05*7.7, FAR
    for h in (.08, .04, .02):
        z, lo, hi = rk4(far, b1, b2, h, int(5e4/h), int(2000/h))
        print(f"RK4 h={h}, time 50000, last 2000: Y1 {np.exp(lo[0]):.5g}-{np.exp(hi[0]):.5g}, "
              f"Y2 {np.exp(lo[1]):.5g}-{np.exp(hi[1]):.5g}, ratio Y2 {np.exp(hi[1]-lo[1]):.2f}", flush=True)


def part_orbit():
    b1, b2 = 2.2, 2.05*7.7
    z = rk4(FAR, b1, b2, .05, 400000, 0)[0]
    # shooting: unknown state z and period T, phase condition f(z_ref).(z-z_ref)=0
    for h0 in (.02, .01):
        zr, T = z.copy(), 137.0
        for it in range(12):
            n = int(round(T/h0)); g = lambda q, T: rk4(q, b1, b2, T/n, n, 0)[0]
            e = g(zr, T)
            M = np.empty((7, 7))
            for j in range(7):
                dq = np.zeros(7); dq[j] = 1e-6
                M[:, j] = (g(zr+dq, T)-g(zr-dq, T))/2e-6
            K = np.zeros((8, 8)); K[:7, :7] = M-np.eye(7); K[:7, 7] = F(e, b1, b2); K[7, :7] = F(zr, b1, b2)
            step = np.linalg.solve(K, np.append(zr-e, 0))
            zr, T = zr+step[:7], T+step[7]
            if np.abs(step).max() < 1e-10: break
        mu = np.linalg.eigvals(M)
        print(f"periodic orbit, step ~{h0}: period {T:.8f}, residual {np.abs(e-zr).max():.1e}, "
              f"|Floquet multipliers| {np.round(np.sort(np.abs(mu))[::-1], 6)}", flush=True)


def part_basin():
    b1, b2 = 2.2, 2.05*7.7
    # basin: near start stays, how far can the infected be pushed?
    xe, _, _ = equilibrium("2.05")
    xe = np.array([float(v) for v in xe])
    base = np.array([xe[0], xe[5], xe[6], *np.log([xe[1], xe[2], xe[3], xe[4]])])
    for c in (.9, .7, .5, .3, .1, .01):
        q = base.copy(); q[4] += np.log(c); q[6] += np.log(c)
        _, lo, hi = rk4(q, b1, b2, .04, int(2e4/.04), int(500/.04))
        print(f"start at the equilibrium with strain 2 times {c}: late max/min of strain 2 = {np.exp(hi[1]-lo[1]):.4g}", flush=True)


globals()["part_"+sys.argv[1]]()
