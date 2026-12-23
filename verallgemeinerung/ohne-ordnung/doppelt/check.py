"""Numerical attack on ../DOPPELT.md (floating point, evidence only).
steps    every inequality of the proof at random points          net [control]  V' from the model on random networks (control: V without its omega^2 term)
lines    every single estimate of section 5, case by case   sim   trajectories of networks whose cities violate (K) and (B) but satisfy (Z)"""
import sys, time, warnings
import numpy as np
warnings.filterwarnings('ignore')
rng = np.random.default_rng(20261223)
h = lambda v: v - 1 - np.log(v)

def steps(T):
    names, worst, count = {}, {}, 0; t0 = time.time()
    def need(nm, v, sc, mask=True):
        v = np.where(mask & np.isfinite(sc), v/sc, np.inf); worst[nm] = min(worst.get(nm, np.inf), np.nanmin(v)); names[nm] = names.get(nm, 0) + int((v < -1e-11).sum())
    while time.time() - t0 < T:
        n = 1_000_000; U = rng.random
        k = 1 + (1e-9 + U(n))**rng.choice([.2, 1, 3]); k = np.minimum(k, 2); y0 = np.where(U(n) < .3, 1, U(n)**rng.choice([.1, 1, 3]))
        g = np.where(U(n) < .15, 0, 10**rng.uniform(-4, 4, n)); gx = g + 1 - y0; ok = gx > 1e-9; k, y0, g, gx = k[ok], y0[ok], g[ok], gx[ok]; n = k.size; count += n
        Y = 1 + g; ka = (k - 1)*gx; b = y0 + k*gx; a = k*gx/b; ct = k/((k - 1)*b); kg = k*gx
        f = U(n)**rng.choice([.3, 1, 4]); w = np.where(U(n) < .5, -(1 - 1/k)*y0*f, ka*f); N = Y + w; M = 1 + w; pm = N/gx; c = U(n)
        p = np.where(c < .35, pm*U(n)**.3, np.where(c < .7, np.exp(rng.normal(size=n)*10**rng.uniform(-3, 0, n)), 10**rng.uniform(-6, 0, n)*pm)); p = np.minimum(p, pm); q = np.sqrt(p)
        xi = g/N; K = M/N; m = np.maximum(N - g*p, 0); Q = w + ka*(p - 1); rh = m/q; cc = 1 + xi - xi*q; B0 = xi*(q - 1) - (1 + xi)*np.log(q)
        lam = np.sign(U(n) - .5)*10**rng.uniform(-4, 1.2, n); u = M*q*np.exp(lam)
        F = 2*h(1/q) + 2*w*(1/q - 1) + M*xi*(q - 1)**2 + (gx - g)*h(p) + a*w*(p - 1) + ct*w*w
        Hm, Hp = h(1/p), h(p); sc = 1 + Y*np.abs(np.log(p)) + 1/p + kg*p + M
        need('facts: Q <= N', N - Q, N); need('facts: -Q <= m', m + Q, N); need('facts: kappa p <= N', N - ka*p, N); need('facts: N >= g_x', N - gx, N)
        need('facts: 1/N <= c~, 1/Y <= c~', np.minimum(ct*N, ct*Y) - 1, ct*N)
        need('F >= 0', F, sc); need('F >= c~ w^2 (q<=1<=M, or q>=1>=M)', F - ct*w*w, sc, ((q <= 1) & (w >= 0)) | ((q >= 1) & (w <= 0)))
        for nm, ep, th in (('A', .25, 1.), ('B', 1., 10.)):
            J = 2*rh*(np.cosh(lam) - 1) + ep*Q*(xi*q*(np.exp(lam) - 1 - lam) - cc*lam); sJ = 1 + rh*np.exp(np.abs(lam)) + np.abs(Q)*(1 + np.abs(lam)); wm = np.abs(Q)
            need(nm + ' loss, q<=1, Q>=0', J + ep**2*Q**2/rh, sJ, (q <= 1) & (Q >= 0)); need(nm + ' loss, q<=1, Q<0', J + ep**2*Q**2*cc**2/(2*rh), sJ, (q <= 1) & (Q < 0))
            need(nm + ' loss, q>=1, Q>0', J + np.minimum(np.minimum(ep**2*Q**2/(4*rh), ep*Q*q/2), ep*Q*np.log(1 + q)), sJ, (q >= 1) & (Q > 0))
            need(nm + ' loss, q>=1, Q<0', J + np.minimum(ep**2*Q**2/(2*(2 - ep)*rh), ep*wm*np.log(1 + 2*ep*q)), sJ, (q >= 1) & (Q <= 0))
            # total after inserting the loss bounds
            loss = np.where(q <= 1, np.where(Q >= 0, ep**2*Q**2/rh, ep**2*Q**2*cc**2/(2*rh)),
                np.where(Q > 0, np.minimum(np.minimum(ep**2*Q**2/(4*rh), ep*Q*q/2), ep*Q*np.log(1 + q)), np.minimum(ep**2*Q**2/(2*(2 - ep)*rh), ep*wm*np.log(1 + 2*ep*q))))
            need(nm + ' total with loss bound', F + th*((Y + ka)*Hm + kg*Hp) + K*(ep*Q*B0 - loss), sc)
            E = (1 + th*(Y + ka))*Hm + (gx - g + th*kg)*Hp - (u - 1)*(1 - 1/p) + a*w/ka*Q + K*(1 - M/u)*(u - m) + ep*Q*K*(xi*(u/M - 1) - (1 + xi)*np.log(u/M))
            need(nm + ' E >= 0', E, sc + u*(1 + 1/p) + K*M*m/u + np.abs(Q*np.log(u/M)))
    print(f'{count} points'); [print(f'{nm:38s} smallest scaled value {worst[nm]: .1e}   below -1e-11: {names[nm]}') for nm in worst]

def lines(T):
    """section 5 line by line: cost (left) <= claimed bound (right) in each case; names follow ../DOPPELT.md"""
    names, worst, hits = {}, {}, {}; t0 = time.time(); count = 0
    def need(nm, left, right, mask):
        v = np.where(mask, (right - left)/(1e-300 + np.abs(left) + np.abs(right)), np.inf); worst[nm] = min(worst.get(nm, np.inf), np.nanmin(v)); names[nm] = names.get(nm, 0) + int((v < -1e-9).sum()); hits[nm] = hits.get(nm, 0) + int(mask.sum())
    while time.time() - t0 < T:
        n = 1_000_000; U = rng.random; k = 1 + (1e-6 + (1 - 1e-6)*U(n))**rng.choice([.2, 1, 3]); y0 = np.where(U(n) < .3, 1, U(n)**rng.choice([.1, 1, 3])); g = np.where(U(n) < .1, 0, 10**rng.uniform(-3, 3, n)); gx = g + 1 - y0
        ok = gx > 1e-6; k, y0, g, gx = k[ok], y0[ok], g[ok], gx[ok]; n = k.size; count += n; Y = 1 + g; ka = (k - 1)*gx; kg = k*gx; b = y0 + kg; a = kg/b; ct = k/((k - 1)*b)
        w = np.where(U(n) < .5, -(1 - 1/k)*y0*U(n), ka*U(n)**rng.choice([1, 4])); N = Y + w; M = 1 + w; pm = N/gx
        p = np.where(U(n) < .4, 1 + np.minimum(U(n)*rng.choice([1.25, 3, 15, 200]), .999*np.maximum(pm - 1, -.5)), U(n)**rng.choice([.1, 1, 3])*np.minimum(pm, 1)); p = np.minimum(p, pm*(1 - 1e-9)); p = np.where(np.abs(p - 1) < 1e-3, p*1.002, p); p = np.minimum(p, pm*(1 - 1e-9)); keep = np.abs(p - 1) > 5e-4
        q = np.sqrt(p); v = 1/q; t = np.log(q); xi = g/N; K = M/N; m = N - g*p; Q = w + ka*(p - 1); rh = m/q; cc = 1 + xi - xi*q; B0 = xi*(q - 1) - (1 + xi)*t; Hm, Hp = h(1/p), h(p); lo, hi = keep & (q < 1), keep & (q > 1); up, dn = w >= 0, w < 0; ps = -w; ph = ps/Y; X = v - 1; W = -Q
        for nm, e, th in (('A', .25, 1.), ('B', 1., 10.)):
            l1 = K*e*e*Q*Q*cc*cc/(2*rh); f = K*e*np.abs(Q*B0); i1, i2, i3 = K*e*e*Q*Q/(4*rh), K*e*Q*q/2, K*e*Q*np.log(1 + q); A = nm == 'A'
            need(nm + ' 1a', K*e*e*Q*Q/rh, ct*w*w, lo & (Q >= 0)); need(nm + ' 1b w>=0', f + l1, (e + 4*e*e)*ka*Hm, lo & up & (Q < 0)); need(nm + ' 1b w<0 log', f, e*(ps*X + ka*Hm), lo & dn); need(nm + ' 1b w<0 loss', l1, .6*e*e*W*W/N, lo & dn)
            need(nm + ' 1b w<0 rest', 0*X, h(v*v) + .9*ph**2 - 2.25*ph*X if A else 10*h(v*v) + .16*ph**2 - 3*ph*X, lo & dn)
            P = hi & (Q > 0); half = m >= M/2; q34 = m >= .75*M
            need(nm + ' 2a log', f, e*Y*Hm, P & dn); need(nm + ' 2a q>=2', f + i3, 2.6*e*Y*Hm, P & dn & (q >= 2)); need(nm + ' 2a m>=M/2', i1, e*e*q*ka*Hp, P & dn & (q <= 2) & half); need(nm + ' 2a m<M/2', i2, 2*e*q*ka*Hp, P & dn & (q <= 2) & ~half)
            need(nm + ' 2b log', f, e*w*t + e*(Y + ka)*Hm, P & up); need(nm + ' 2b q>=2', f + i3, 2.6*e*(w*t + (Y + ka)*Hm), P & up & (q >= 2)); need(nm + ' 2b q>=2 rest', w*(2 + 2.6*e*t), th*kg*Hp, P & up & (q >= 2))
            R = hi & (Q <= 0); l2, l3 = K*e*e*W*W/(2*(2 - e)*rh), K*e*W*np.log(1 + 2*e*q); need(nm + ' 3 q>=4', np.minimum(l2, l3), th*Hm, R & (q >= 4))
            if A:
                need('A 2b m>=M/2', i1, ct*w*w/8 + ka*Hp/4, P & up & (q <= 2) & half); need('A 2b m<M/2', i2, a*w*(p - 1) + ka*Hp, P & up & (q <= 2) & ~half); need('A 2b rest', 2.25*w*t, 7/8*w*w/Y + .75*Y*Hm + gx*Hp, hi & up & (q <= 2))
                need('A 3 m>=M/2', l2, ps**2/(7*N), R & (q <= 4) & half); need('A 3 m<M/2', l2, np.minimum(M*M/(14*N), kg*Hp), R & (q <= 4) & ~half)
            else:
                s = P & up & (q <= 1.5); need('B 2b m>=3M/4', i1, .75*ct*w*w + 3*ka*Hp, s & q34); need('B 2b m>=3M/4 rest', 3*w*t, w*w/(4*Y) + 9*Y*Hm, s); need('B 2b m<3M/4', i2, 10*kg*Hp + 4*Y*Hm + .6*w*w/N, s & ~q34); need('B 2b m<3M/4 rest', 3*w*t, .4*w*w/Y + 5*Y*Hm, s)
                s = P & up & (q >= 1.5) & (q <= 2); need('B 2b q>=3/2', i2, w + 9*(Y + ka)*Hm, s); need('B 2b q>=3/2 rest', 3*w*t + w, 10*kg*Hp, s)
                need('B 3 3/2<=q<=4', l2, 10*Hm, R & (q >= 1.5) & (q <= 4)); need('B 3 m>=3M/4', l2, ps**2/N, R & (q <= 1.5) & q34); need('B 3 m<3M/4', l2, ps**2/N + 10*kg*Hp + 10*Y*Hm, R & (q <= 1.5) & ~q34)
    print(f'{count} points'); [print(f'{nm:22s} points {hits[nm]:9d}   smallest (right-left)/(right+left) {worst[nm]: .1e}   violated: {names[nm]}') for nm in worst]

def network(kr, vac=True):
    """random network; every city has a - tau nu = k q1 with k in kr; equilibrium prescribed"""
    n = rng.integers(1, 5); sd = rng.choice([1., 2.]); C = []
    while len(C) < n:
        mI, mR, ga, de = np.exp(rng.normal(size=4)*sd); nu = 0 if not vac or rng.random() < .4 else ga*np.exp(rng.normal()*1.5)
        r, e = ga + mI, de + mR; dq = np.hypot(r - e, 2*np.sqrt(ga*de)); q2 = (r + e + dq)/2; q1 = (ga*mR + mI*de + mI*mR)/q2; tau = (r - q1)/ga; k = rng.uniform(*kr); mS = k*q1 + tau*nu - nu
        if mS <= 1e-3*q1: continue
        a = mS + nu; x0 = mS*e/(a*e - de*nu); X = x0/(1 + np.exp(-rng.normal()*2)); Yy = (x0 - X)*(a*e - de*nu)/(r*e - ga*de); C.append((mS, mI, mR, ga, de, nu, r, e, a, q1, q2, tau, k, X, Yy, (ga*Yy + nu*X)/e))
    C = np.array(C).T; X, Yy, r = C[13], C[14], C[6]; sat = np.where(rng.random((n, n)) < .5, 0, np.exp(rng.normal(size=(n, n)))/Yy)
    B = rng.random((n, n))**3 + 1e-3; B /= B.sum(1, keepdims=True); lead = np.linalg.eig(B.T); mm = np.abs(lead[1][:, np.argmax(lead[0].real)].real); J = r*Yy
    W = B*(J/X)[:, None]/(Yy/(1 + sat*Yy)); return C, W, sat, mm/J

DROP = False
def parts(C):
    mS, mI, mR, ga, de, nu, r, e, a, q1, q2, tau, k, X, Yy, Z = C; T = q2*Z/ga; g = (1 - nu/ga)*X/T; gx = X/T; ka = (k - 1)*gx; aa = k*gx/(1 + g - gx + k*gx)*(not DROP); return T, np.maximum(g, 0), gx, ka, aa, de*Z

def rhs(C, W, sat, x, y, z):
    mS, mI, mR, ga, de, nu, r, e, a = C[:9]; F = (W*(y[..., None, :]/(1 + sat*y[..., None, :]))).sum(-1); return mS - a*x + de*z - x*F, x*F - r*y, ga*y + nu*x - e*z

def Vdot(C, W, sat, c, x, y, z):
    q1, q2, tau, k, X, Yy, Z = C[9:]; T, g, gx, ka, aa, D = parts(C); w = (x + y + tau*z - X - Yy - tau*Z)/T; u = z/Z; M = 1 + w; K = M/(M + g); xi = g/(M + g)
    Pu = K*(1 - M/u); Pw = K*(xi*(u/M - 1) - (1 + xi)*np.log(u/M)); VP = D*(aa*w/ka/q1 + Pw/q2)/T; dx, dy, dz = rhs(C, W, sat, x, y, z)
    t = np.stack([(1 - X/x + VP)*dx, (1 - Yy/y + VP)*dy, tau*VP*dz + D*Pu/q2/Z*dz]); return (c*t.sum(0)).sum(-1), (c*np.abs(t).sum(0)).sum(-1)

def Vfun(C, c, x, y, z):
    q1, q2, tau, k, X, Yy, Z = C[9:]; T, g, gx, ka, aa, D = parts(C); w = (x + y + tau*z - X - Yy - tau*Z)/T; M = 1 + w
    return (c*(X*h(x/X) + Yy*h(y/Yy) + D*(aa*w*w/(2*ka*q1) + M*M/(M + g)*h(z/Z/M)/q2))).sum(-1)

def net(T, control):
    global DROP; DROP = control
    t0 = time.time(); nets = bad = pts = 0; worst = -np.inf; gerr = 0
    while time.time() - t0 < T:
        C, W, sat, c = network((1.001, 2)); n = W.shape[0]; S = 3000; mS, q1, tau, k, X, Yy, Z = C[0], *C[[9, 11, 12, 13, 14, 15]]
        lo, hi = mS/(k*q1), mS/q1; Ps = X + Yy + tau*Z; near = 10**rng.uniform(-3, 0, (S, 1)); P = Ps + near*(lo + (hi - lo)*rng.random((S, n)) - Ps)
        d = rng.dirichlet([.5, .5, .5], (S, n)); d = np.where(rng.random((S, n, 1)) < .3, d**4 + 1e-12, d + 1e-9); d /= d.sum(-1, keepdims=True); eqd = np.stack([X, Yy, tau*Z], -1)/Ps[:, None]; mix = near[..., None]; d = mix*d + (1 - mix)*eqd
        x, y, z = P*d[..., 0], P*d[..., 1], P*d[..., 2]/tau
        v, s = Vdot(C, W, sat, c, x, y, z); rel = np.nanmax(v/s); nets += 1; pts += S; bad += rel > 1e-9; worst = max(worst, rel)
        if nets % 50 == 0:   # gradient against finite differences of V
            dx, dy, dz = rhs(C, W, sat, x, y, z); ep = 1e-6*np.min(np.stack([x/np.abs(dx), y/np.abs(dy), z/np.abs(dz)]), axis=(0, 2))[:, None]; fd = (Vfun(C, c, x + ep*dx, y + ep*dy, z + ep*dz) - Vfun(C, c, x - ep*dx, y - ep*dy, z - ep*dz))/(2*ep[:, 0]); gerr = max(gerr, np.nanmedian(np.abs(fd - v)/s))
    print(f"{'control, V without omega^2 term' if control else 'V'}: {nets} networks, {pts} states, V' > 0 in {bad} networks, largest V'/scale {worst:.1e}, median gradient error {gerr:.1e}")

def sim(T):
    from scipy.integrate import solve_ivp
    t0 = time.time(); n_ = fail = viol = 0; far = 0
    while time.time() - t0 < T:
        C, W, sat, c = network((1.2, 2)); n = W.shape[0]; X, Yy, Z = C[13:]; f = lambda t, s: np.concatenate(rhs(C, W, sat, *s.reshape(3, n))); E = np.r_[X, Yy, Z]
        # condition (B) of SATZ.md
        mS, r, e, a = C[0], C[6], C[7], C[8]; L = r*e - C[3]*C[4]; Mm = a*e - C[4]*C[5]; ep = np.minimum(np.minimum(a, r*Mm/L), (e*Mm + a*r*r + C[3]*C[4]*(r + a + e))/(r*r + e*e + 2*C[3]*C[4])); Pp = mS/(a*X); Fs = r*Yy/X
        okB = np.where(Pp >= 1, (Fs < ep*(1 + Pp)) & (Fs < 2*(ep - a + a*Pp)), Fs < 2*ep*Pp); viol += (~okB).any()
        J = np.array([(f(0, E + d) - f(0, E - d))/(2e-6*E[i]) for i, d in enumerate(np.diag(1e-6*E))]).T; rate = -np.linalg.eigvals(J).real.max(); s0 = E*np.exp(rng.normal(size=3*n)*2); s0[n:2*n] *= 10**rng.uniform(-3, 0)
        for method in ('LSODA', 'BDF', 'Radau'):   # the next solver only if the first one gives up
            s = solve_ivp(f, (0, 60/rate), s0, method=method, rtol=1e-8, atol=1e-12*E)
            if s.success and np.isfinite(s.y[:, -1]).all(): break
        n_ += 1; dist = np.abs(s.y[:, -1]/E - 1).max(); far = max(far, dist); fail += not dist < 1e-4
    print(f'{n_} networks ({viol} with a city violating (B), all cities violate (K)): {fail} did not reach the equilibrium, largest relative distance {far:.1e}')

if __name__ == '__main__':
    T = float(sys.argv[2]); {'steps': lambda: steps(T), 'lines': lambda: lines(T), 'net': lambda: net(T, 'control' in sys.argv), 'sim': lambda: sim(T)}[sys.argv[1]]()
