"""V' of Theorem 4 computed directly from the model on mixed networks (floating point, evidence only).
Per city: (2) of DOPPELT.md for Z, the function of [H] (cases I, IIa, IIb, IIc, closed) for K and C, S_eps + U of [O] for B (omega = 0).
Claim: sum c_i V_i' <= 0 at every admissible state inside range (3)."""
import sys, time
import numpy as np
from model import *
def h1(x): return np.where(np.abs(x) < 1e-3, x*x*(.5 - x*(1/3 - x*(.25 - x*(.2 - x/6)))), x - np.log1p(np.maximum(x, -1 + 1e-300)))

def hw(c):
    """t, w, kappa of [H]"""
    ga, de, nu, a, r, e, X, Z, D = c.ga, c.de, c.nu, c.a, c.r, c.e, c.X, c.Z, c.de*c.Z
    if c.kind == 'C': return 1., 1., (D/ga if nu < ga else de/(de + ga)), 'C'
    if nu >= ga: t = c.tau; return t, de*ga/(e*r - de*ga), de/(e + t*ga), 'I'
    f = lambda t: t*e - de - t*(r - t*ga); H = lambda t: f(t)*Z - (1 - nu/ga)*(r - t*ga)*X; cc = (r - a)/(ga - nu)
    if c.k == 1.: t = c.tau; P = X + c.Y + t*Z; return t, (1 + 2*P/(t*Z))*D/((r - t*ga)*P), D/(ga*P), 'IIc'
    if H(cc) >= 0:
        lo, hi = 0., cc
        for _ in range(200):
            t = (lo + hi)/2
            if H(t) < 0: lo = t
            else: hi = t
        P = X + c.Y + t*Z; return t, D/((r - t*ga)*P), D/(ga*P), 'IIa'
    t = cc; P = X + c.Y + t*Z; return t, (ga - nu)*X/(ga*P)*D/(f(t)*Z), D/(ga*P), 'IIb'

def lossparts(c, x, y, z, dx, dy, dz, J, mode, stat):
    """list of the terms of V_i' (returned separately to get a scale for round-off)"""
    p, v = x/c.X, y/c.Y; out = [(1 - 1/v)*dy]; D = c.de*c.Z
    if c.kind == 'B':
        a, r, e, ga, de, nu = c.a, c.r, c.e, c.ga, c.de, c.nu; k = r + e; L, M, eps = c.L, c.M, c.eps
        A = np.array([[-L, -k, -1.], [M, a + e, 1.], [ga*a - nu*r, ga - nu, 0.]])          # (2) with omega = 0
        s = np.maximum(np.abs(A).max(0), 1e-300)
        if np.linalg.cond(A/s) > 1e6: stat['skip'] = stat.get('skip', 0) + 1; return None
        xi = np.linalg.solve(A, np.stack([x - c.X, y - c.Y, z - c.Z])); d2, d1, d0 = r + a + e, M + r*(a + e), r*M; Jt = J - c.J
        x3 = Jt - d2*xi[2] - d1*xi[1] - d0*xi[0]
        S0 = L*xi[2] + (d2*L + d0)*xi[1] + (d1*L + d0*k)*xi[0] - eps*(2*L*xi[1] + 2*k*L*xi[0])
        S1 = k*xi[2] + (d2*k + d1 - L)*xi[1] + (d2*L + d0)*xi[0] - eps*(2*k*xi[1] + 2*L*xi[0]); S2 = xi[2] + k*xi[1] + L*xi[0]
        q = .1 if mode == 'S01' else 1.
        out += [q*S0*xi[1]/c.X, q*S1*xi[2]/c.X, q*S2*x3/c.X, np.where(p < c.Pb, -(p - 1)**2/p*dx, 0)]; stat['B'] = stat.get('B', 0) + 1; return out
    out.append((1 - 1/p)*dx)
    if c.kind in 'KC':
        t, w, ka, case = hw(c); P, Ps = x + y + t*z, c.X + c.Y + t*c.Z; dP = dx + dy + t*dz
        if c.kind == 'C': dP = 0*dP
        stat[case] = stat.get(case, 0) + 1; return out + [w*(1 - Ps/P)*dP, ka*(1 - c.Z/z)*dz]
    T = c.q2*c.Z/c.ga; g = (1 - c.nu/c.ga)*c.X/T; gx = c.X/T; ka = (c.k - 1)*gx; y0 = 1 + g - gx; al = c.k*gx/(y0 + c.k*gx)
    om = ((x - c.X) + (y - c.Y) + c.tau*(z - c.Z))/T; M = 1 + om; G = max(g, 0.); u = z/c.Z; dom = (dx + dy + c.tau*dz)/T; stat['Z'] = stat.get('Z', 0) + 1
    if mode == 'noomega': al = 0.
    if mode == 'fixedM': return out + [D/c.q1*al*om*dom/ka, D/c.q2/(1 + G)*(1 - 1/u)*dz/c.Z]
    H = h1((u - M)/M); return out + [D/c.q1*al*om*dom/ka, D/c.q2*M/(M + G)*(1 - M/u)*dz/c.Z, D/c.q2*H*(M*M + 2*M*G)/(M + G)**2*dom, -D/c.q2*(u - M)/(M + G)*dom]

def states(rng, net, S, band=True):
    C = net[0]; n = len(C); x, y, z = np.empty((3, S, n)); near = 10**rng.uniform(-2.5, 0, S)
    for i, c in enumerate(C):
        d = rng.dirichlet([.4, .4, .4], S); sharp = rng.random((S, 1)) < .3; d = np.where(sharp, d**5 + 1e-10, d + 1e-8); d /= d.sum(1, keepdims=True)
        if c.kind == 'Z':
            s = np.array([1, 1, c.tau]); lo, hi = c.mS/(c.k*c.q1), c.mS/c.q1; f = rng.random(S); f = np.where(rng.random(S) < .3, np.round(f), f)
            tot = lo + (hi - lo)*f if band else hi*10**rng.uniform(-3, 2, S)
        else: s = np.ones(3); tot = np.ones(S) if c.kind == 'C' else (c.X + c.Y + c.Z)*np.exp(rng.normal(size=S)*1.5)
        eq = np.array([c.X, c.Y, c.Z])*s; q = near[:, None]*(tot[:, None]*d) + (1 - near)[:, None]*eq; x[:, i], y[:, i], z[:, i] = (q/s).T
    return x, y, z

def run(seed, sec, mode, kw, band=True):
    rng = np.random.default_rng(seed); t0 = time.time(); stat = {}; nets = bad = pts = mixed = 0; worst = -np.inf
    while time.time() - t0 < sec:
        net = network(rng, **kw); C, c = net[0], net[4]; S = 2000; x, y, z = states(rng, net, S, band); dx, dy, dz, J = rhs(net, x, y, z); tot = scale = 0.
        for i, ci in enumerate(C):
            q = lossparts(ci, x[:, i], y[:, i], z[:, i], dx[:, i], dy[:, i], dz[:, i], J[:, i], mode, stat)
            if q is None: break
            q = np.stack(q)*c[i]; tot = tot + q.sum(0); scale = scale + np.abs(q).sum(0)
        else:
            rel = np.nanmax(tot/scale); nets += 1; pts += S; bad += rel > 1e-8; worst = max(worst, rel); mixed += len({ci.kind for ci in C}) > 1
    return nets, mixed, pts, bad, worst, stat
if __name__ == '__main__':
    from multiprocessing import Pool
    sec = float(sys.argv[1]); Z = {'kinds': ['Z']}
    jobs = [('Theorem 4, mixed networks', '', {}, True)]*4 + [('control: without the omega^2 term', 'noomega', {}, True), ('control: M replaced by its value at equilibrium', 'fixedM', {}, True),
            ('control: S_eps times 0.1 in B cities', 'S01', {}, True), ('control: k between 4 and 30', '', {'kmin': 4., 'kmax': 30.}, True),
            ('outside range (3) (no claim there)', '', {}, False)]
    with Pool(4) as P: R = P.starmap(run, [(100 + i, sec if i < 4 else sec/3, m, kw, b) for i, (_, m, kw, b) in enumerate(jobs)])
    nets, mixed, pts, bad = (sum(r[j] for r in R[:4]) for j in range(4)); st = {}
    for r in R[:4]:
        for a, b in r[5].items(): st[a] = st.get(a, 0) + b
    print(f'{jobs[0][0]}: {nets} networks ({mixed} with several city types), {pts} states, V\' > 0 in {bad} networks, largest V\'/scale {max(r[4] for r in R[:4]):.1e}')
    print('  cities by type and case of [H]:', st)
    for (nm, *_), r in zip(jobs[4:], R[4:]): print(f'{nm}: {r[0]} networks, V\' > 0 in {r[3]}, largest {r[4]:.1e}')
