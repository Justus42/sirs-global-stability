"""Independent checks of theorems 5 to 8.  python theorems.py <part>"""
import sys, numpy as np, sympy as sp
from core import *
rng = np.random.default_rng(108)
lu = lambda lo, hi, n: np.exp(rng.uniform(np.log(lo), np.log(hi), n))
h = lambda t: t-1-np.log(t)

def symbolic():
    a,q,P,X,ka,d,x,R = sp.symbols("a q Phi X kappa d x R", positive=True)
    c = 1+a+q; g = 1+q; Rj = (1-X)/(c*P*X)
    print("thm 6: m-summand of H:", sp.simplify(Rj*(1+a*P)*X-(1+a*P)*(1-X)/(c*P)) == 0,
          "| of c Phi^2 H':", sp.simplify(c*P**2*Rj*(a-c*Rj)*X**2-(1-X)*((1+a*P)*X-1)) == 0)
    m0 = (1-g*P)/(1+a*P)
    print("  value at the mean:", sp.simplify((1-m0)*((1+a*P)*m0-1)+g*c*P**2/(1+a*P)) == 0)
    # (4) from the characteristic equation: weight R X, G = r(1+Phi A)/(L + r Phi R C + r)
    L,A,B = sp.symbols("L A B"); r = sp.symbols("r", positive=True); C = 1+A+B
    G = r*(1+P*A)/(L+r*P*Rj*C+r)
    print("  (4):", sp.simplify(Rj*X*G-(1+P*A)/(c*P)*X*(1-X)/(C/c*(1-X)+(1+L/r)*X)) == 0)
    # (6): x = omega/d, r = d(1+a+q/kappa)
    r_ = d*(1+a+q/ka); Az = a/(1+sp.I*x); Bz = q/(1+sp.I*ka*x); Cz = 1+Az+Bz
    re = lambda z: (z+z.subs(sp.I, -sp.I))/2
    mod = sp.simplify((1+P*Az)*(1+P*Az.subs(sp.I,-sp.I)))
    be = re(Cz/c/(1+P*Az)); te = re((1+sp.I*x*d/r_)/(1+P*Az))
    k1,k2 = 1/(1+x**2), 1/(1+ka**2*x**2)
    claim = P*(1+q*k2)+P**2*(a*k1+a*q*k1*k2*(1+ka*x**2)+g*a*k1)+g*P**3*a**2*k1-(1-g*P)*P*a*k1*x**2*d/r_
    print("  (6):", sp.simplify(sp.together((be*(1-m0)+te*m0-m0)*(1+a*P)*mod-claim)) == 0)
    A_,N,I,Rr,al,ga,xi = sp.symbols("A_ N I_ R_ alpha gamma xi", positive=True)
    print("thm 7: P':", sp.expand(A_-d*N-al*I+al/ga*(ga*I-(d+xi)*Rr)-(A_-d*(N+al/ga*Rr)-al*xi/ga*Rr)) == 0)
    n = 3; m = sp.symbols("m1:4", positive=True); R = sp.symbols("R1:4", positive=True); aa = sp.symbols("a1:4"); cc = sp.symbols("c1:4", positive=True)
    HH = sum(m[j]*(R[j]*(1+aa[j]*P)/(1+cc[j]*R[j]*P)-1) for j in range(n)); bI = [m[j]*R[j]*P/(1+cc[j]*R[j]*P) for j in range(n)]
    print("thm 5: Phi H' :", sp.simplify(P*sp.diff(HH, P)-sum(aa[j]*bI[j]/(1+cc[j]*R[j]*P)-bI[j]**2*cc[j]/(m[j]*P) for j in range(n))) == 0)

def known():
    from fractions import Fraction as F
    ex = {k: {u: [F(z).limit_denominator(1000) for z in v] for u, v in p.items()} for k, p in KN.items()}
    for k, p in ex.items():
        n = len(p["A"]); J = range(n)
        r = [p["g"][j]+p["d"][j]+p["a"][j] for j in J]; e = [p["d"][j]+p["x"][j] for j in J]; a = [p["a"][j]/p["d"][j] for j in J]
        g = [1+p["g"][j]/e[j] for j in J]; c = [g[j]+a[j] for j in J]; R = [p["b"][j]*p["t"][j]/r[j] for j in J]; m = [p["b"][j]*p["A"][j]/p["d"][j] for j in J]
        R0 = sum(m[j]*R[j] for j in J)/sum(m); x = [min(a[j], p["a"][j]/p["g"][j]*(1+p["x"][j]/p["d"][j])) for j in J]
        l2, r2 = max(a)*sum(m[j]/c[j] for j in J), sum(m[j]*g[j]/c[j] for j in J)
        lE, rE = sum(m[j]*max(R[j]-1, 0) for j in J), sum(m[j]/(1+x[j])*max(1-R[j], 0) for j in J)
        q = derived(KN[k]); bound = q["d"]/(10*max(1, B8(q).max()))
        print(f"{k}: R0={R0}, zeros {len(roots(q))}; (2) strong {max(a) <= min(g)} ({max(a)} vs {float(min(g)):.3f}), weak {l2 <= r2} (factor {float(l2/r2):.1f}); "
              f"thm 6 part 1 {len(set(a)) == 1 and len(set(c)) == 1}; (E) {lE < rE}, R0(1+max x)={float(R0*(1+max(x))):.1f}; thm 8 alpha/bound max {(q['a']/bound).max():.0f}")

def uniqueness():
    # push H' upwards at a zero under the weak form of (2), by evolution over n=3 groups
    np.seterr(all='ignore')
    def score(z, free, strong=False):
        a = np.exp(z[:, 0:3]); g = 1+np.exp(z[:, 3:6]); R = np.exp(z[:, 6:9]); m = np.exp(z[:, 9:12]); P = np.exp(z[:, 12])[:, None]
        if strong: a = a*(free*g.min(1)/a.max(1))[:, None]
        for _ in range(0 if strong else 60):          # scale a down onto the boundary of (2)
            c = a+g; f = a.max(1)*(m/c).sum(1)/(m*g/c).sum(1)
            a = a*np.minimum(1, (free/f))[:, None]**.7
        c = a+g; ok = strong | (a.max(1)*(m/c).sum(1) <= free*(m*g/c).sum(1)*(1+1e-6))
        hj = m*(R*(1+a*P)/(1+c*R*P)-1); pos = np.where(hj > 0, hj, 0).sum(1); neg = -np.where(hj < 0, hj, 0).sum(1)
        w = np.where(hj > 0, 1, (pos/np.maximum(neg, 1e-300))[:, None]); bad = (pos == 0) | (neg == 0)   # reweighting m makes H=0
        m2 = m*w; c = a+g; ok &= strong | (a.max(1)*(m2/c).sum(1) <= free*(m2*g/c).sum(1)*(1+1e-6)); bI = m2*R*P/(1+c*R*P)
        s = (bI*(a-c*R)/(1+c*R*P)).sum(1)/bI.sum(1)
        return np.where(ok & ~bad, s, -9)
    for free, strong in ((1., True), (3., True), (1., False), (30., False)):
        best = -9
        for rep in range(3):
            Z = rng.normal(0, 3, (600, 13)); f = score(Z, free, strong)
            for it in range(500):
                i, j, k = rng.integers(0, 600, (3, 600)); b = Z[f.argmax()]
                T = np.where(rng.random(Z.shape) < .7, Z+.6*(b-Z)*(rng.random((600, 1)) < .5)+.6*(Z[j]-Z[k]), Z); T = np.clip(T, -14, 14)
                ft = score(T, free, strong); u = ft > f; Z[u], f[u] = T[u], ft[u]
            best = max(best, f.max())
        print(f"thm 5, {'strong' if strong else 'weak'} form of (2), a scaled to {free:g} times the bound: largest Phi H'/sum bI at a zero of H found: {best:.4g}")
    cnt = [0, 0]; two = 0
    for tr in range(20000):
        n = rng.integers(2, 6); q = {"al": np.full(n, lu(1e-2, 1e4, 1)[0]), "q": np.full(n, lu(1e-3, 1e3, 1)[0]), "R": lu(1e-2, 50, n), "m": lu(1e-4, 1e4, n)}; q["c"] = 1+q["al"]+q["q"]
        R0 = (q["m"]*q["R"]).sum()/q["m"].sum(); k = len(roots(q)); two += (k != (R0 > 1)); cnt[int(R0 > 1)] += 1
    print(f"thm 6 part 1: {cnt[1]} networks R0>1, {cnt[0]} with R0<1, wrong number of equilibria: {two}")

def stability():
    top = -9; bad = 0; cnt = 0
    while cnt < 12000:
        n = rng.integers(2, 6); d, g, x, a = lu(1e-3, 10, 1), lu(1e-2, 1e3, 1), lu(1e-3, 1e3, 1)*(rng.random() < .85), lu(1e-3, 1e4, 1)
        p = dict(A=lu(1e-3, 1e3, n)*d, d=np.full(n, d), g=np.full(n, g), x=np.full(n, x), a=np.full(n, a), b=lu(1e-1, 10, n), t=1.)
        r = d+g+a; Rj = lu(1e-3, 30, n); p["t"] = Rj*r/p["b"]; q = derived(p); z = roots(q)
        if (q["m"]*q["R"]).sum() <= q["m"].sum()*1.001: continue
        ev = np.linalg.eigvals(jac(q, state(q, z[0]))).real.max()/d[0]; cnt += 1; bad += ev >= 0; top = max(top, ev)
    print(f"thm 6 part 2: {cnt} networks, unstable {bad}, largest Re/d {top:.3g}")
    # adversarial: maximise Re(lhs - rhs) of (4) on the imaginary axis for two groups, own formula with G
    best = -9
    for rep in range(4):
        Z = rng.normal(0, 3, (800, 7))
        def f(Z):
            a, qq, X_, om = [np.exp(np.clip(Z[:, k], -12, 12)) for k in range(4)]; ka = 1/(1+np.exp(Z[:, 4])); R1 = 1+np.exp(np.clip(Z[:, 5], -12, 12)); R2 = 1/(1+np.exp(Z[:, 6])); c = 1+a+qq; P = X_/(1+X_)/(1+qq)
            r = 1+a+qq/ka; A = a/(1+1j*om); C = 1+A+qq/(1+1j*ka*om); u = [R*(1+a*P)/(1+c*R*P)-1 for R in (R1, R2)]
            w = [1/abs(u[0]), 1/abs(u[1])]; ok = u[0]*u[1] < 0
            bI = [w[k]*R/(1+c*R*P) for k, R in enumerate((R1, R2))]; G = [r*(1+P*A)/(1j*om+r*P*R*C+r) for R in (R1, R2)]
            return np.where(ok, (bI[0]*(G[0].real-1)+bI[1]*(G[1].real-1))/(bI[0]+bI[1])/np.minimum(1, P*c+om), -9)
        F = f(Z)
        for it in range(500):
            j, k = rng.integers(0, 800, (2, 800)); T = np.where(rng.random(Z.shape) < .7, Z+.6*(Z[F.argmax()]-Z)*(rng.random((800, 1)) < .5)+.6*(Z[j]-Z[k]), Z); FT = f(T); u = FT > F; Z[u], F[u] = T[u], FT[u]
        best = max(best, F.max())
    print(f"  search for Re >= 0 of the characteristic function on the imaginary axis: largest value {best:.3g}")
    q = derived(dict(A=[58.36, 98e4], d=[1, 1e4], g=[13230, 1.001e8], x=[.323, 14.951], a=[1.001, .98e8], b=[1, 1], t=[1, 1])); q["b"] = np.ones(2)
    q["t"] = np.array([3.711, .272])*q["r"]; q["R"] = np.array([3.711, .272]); z = roots(q); ev = np.linalg.eigvals(jac(q, state(q, z[0])))
    print("  example after thm 6: max a, min g =", q["al"].max(), (1+q["q"]).min(), "R0 =", (q["m"]*q["R"]).sum()/q["m"].sum(), "zeros", z, "ev>0:", ev[ev.real > 0])

def extinction():
    from scipy.integrate import solve_ivp
    def run(q, y0, T, stop=True):
        n = y0.shape[1]
        def f(t, z):
            y = z.reshape(3, n).copy(); y[1] = np.exp(y[1]); D = rhs(q, y); D[1] /= y[1]; return D.ravel()
        z = y0.copy(); z[1] = np.log(z[1]); ev = lambda t, z: z[n:2*n].max()+150; ev.terminal = stop
        s = solve_ivp(f, (0, T), z.ravel(), method="LSODA", rtol=1e-8, atol=1e-10, events=ev); y = s.y.reshape(3, n, -1); y[1] = np.exp(y[1]); return s.t, y
    ok = eq = ran = 0; low = 9
    while ran < 150:
        n = rng.integers(2, 5); p = dict(d=lu(.05, 2, n), g=lu(.1, 20, n), x=lu(.05, 10, n), a=lu(.05, 200, n)*(rng.random(n) < .8), b=lu(.5, 5, n), t=1.); p["A"] = lu(.1, 10, n)*p["d"]
        r = p["d"]+p["g"]+p["a"]; Rj = np.where(rng.random(n) < .5, rng.uniform(1, 3, n), rng.uniform(0, 1, n)); p["t"] = Rj*r/p["b"]; q = derived(p)
        if not (Rj > 1).any() or not (Rj < 1).any(): continue
        # move onto (E) with 3 percent room by rescaling the sizes of the groups with R>1
        L, Rr = (q["m"]*np.maximum(Rj-1, 0)).sum(), (q["m"]/(1+x7(q))*np.maximum(1-Rj, 0)).sum(); p["A"] = np.where(Rj > 1, p["A"]*.97*Rr/L, p["A"]); q = derived(p)
        eq += len(roots(q)); f = rng.dirichlet(np.ones(3), n).T*.98+.0066; t, y = run(q, q["N0"]*lu(.2, 2, n)*f, 4000/p["d"].min()); ran += 1; ok += y[1, :, -1].max() < 1e-6*q["N0"].min()
    print(f"thm 7: {ran} networks on (E) with 3% room: infection gone in {ok}, endemic equilibria {eq}")
    for tr in range(80):
        n = 2; p = dict(d=lu(.05, 2, n), g=lu(.1, 20, n), x=lu(.05, 10, n), a=lu(.05, 200, n), b=np.ones(n), t=1.); p["A"] = lu(.1, 10, n)*p["d"]; p["t"] = lu(1, 1e3, n)*(p["d"]+p["g"]+p["a"])
        q = derived(p); t, y = run(q, q["N0"]*np.array([[.5]*n, [.4]*n, [.1]*n]), 60/p["d"].min(), False); late = t > 40/p["d"].min(); low = min(low, (y.sum(0)[:, late].min(1)*(1+x7(q))/q["N0"]).min())
    print(f"  lemma: smallest late N(1+x)/N0 over 80 runs with large R: {low:.5f} (must be >= 1)")

def lyapunov():
    for fac in (1, 1e3, 1e6):
        worst = -9; viol = 0; d3 = 9e9; cnt = 0; w9 = 9e9
        for tr in range(400):
            n = rng.integers(1, 5); p = dict(d=lu(.02, 5, n), g=lu(.02, 50, n), x=lu(.02, 50, n), a=np.zeros(n), b=lu(.1, 10, n), t=1.); p["A"] = lu(.01, 100, n)*p["d"]; Rj = lu(.1, 20, n)
            p["a"] = 0*p["d"]
            for _ in range(80):                     # alpha exactly on (8), depends on alpha through r and R
                p["t"] = Rj*(p["d"]+p["g"]+p["a"])/p["b"]; q = derived(p); Bh = max(1, B8(q).max()); p["a"] = p["d"]/(10*Bh)*fac
            p["t"] = Rj*(p["d"]+p["g"]+p["a"])/p["b"]; q = derived(p); Bh = max(1, B8(q).max()); z = roots(q)
            if (q["m"]*q["R"]).sum() <= 1.01*q["m"].sum() or len(z) != 1: continue
            y0 = state(q, z[0]); N0 = y0.sum(0); s0, i0, r0 = y0/N0; nu0 = p["A"]/N0; J = q["r"]*i0; Bj = B8(q); pj = q["b"]*N0/(q["b"]*N0).sum(); Ph = (pj*i0).sum(); pi = pj*i0/Ph
            K = p["d"]/(4.44*Bh*p["a"]**2*i0); al, xi, g, e, d = p["a"], p["x"], p["g"], q["e"], p["d"]; k0 = 1+(nu0-xi*i0)/e
            for _ in range(60):
                lo, hi = q["A"]/(d+al)/N0, q["N0"]/N0; nn = lo+(hi-lo)*rng.random(n)
                if rng.random() < .3: fr = np.array([s0, i0, r0])*np.exp(rng.normal(0, lu(1e-3, 1, 1), (3, n)))
                else: fr = rng.dirichlet(np.ones(3)*rng.choice([.1, 1, 5]), n).T+1e-12
                fr = fr/fr.sum(0); N = N0*nn; y = fr*N; dy = rhs(q, y); dN = dy.sum(0); s, i, rho = fr; ds, di, dr = (dy*N-y*dN)/N**2
                T = N+al/g*y[2]; G0 = g+al*r0; T0 = N0*G0/g; dT = dN+al/g*dy[2]
                den = e*T-p["A"]; rz = np.where(den > 0, np.clip(g*(p["A"]-d*T)/(al*np.where(den > 0, den, 1)), 0, 1), 1)
                U = [(1-s0/s)*ds, (1-i0/i)*di, (al*(rho-r0)+xi*r0*(1-r0/rho))/(g+al*rho)*dr, nu0/al*(N-N0)/(N*N0)*dN, nu0*G0/(e*al)*(T-T0)/(T*T0)*dT, k0*(r0-rz)/T*dT]
                hp = K*(1-1/nn)*dN/N0; terms = pi*np.array([u/J for u in U]+[hp]); dV = Ph*terms.sum(); claim = -6.29*Bh*(pj*(nn-1)**2).sum(); sc = Ph*abs(terms).sum()
                sg, w, k = s/s0, i/i0, rho/r0; qq = 1/nn; L = dT/T
                D = nu0*(h(1/sg)+(1-s)*(qq-1)*(1/sg-1/qq))+xi*r0*(h(1/sg)+(1-s)*(k-1)*(1/sg-1/k))+d*s0*h(sg)+d*nu0*(1-s0)/(al*i0)*(qq-1)**2/qq+k0*L*(rz-rho)
                far = abs(w-1) > 1e-3
                if far.any(): d3 = min(d3, (D/J/(i0/(4*Bj)*(w-1)**2))[far].min())
                eta = nn/(pj*nn).sum()-1; lhs9 = (pi*sum(U)/J).sum(); rhs9 = (pi*(h(1+eta)+eta*(w-1)-D/J)).sum(); viol += lhs9 > rhs9+1e-9*(abs(pi*np.array(U)/J).sum()+(pi*D/J).sum())
                worst = max(worst, (dV-(claim if fac == 1 else 0))/sc); cnt += 1
        print(f"thm 8, alpha = {fac:g} x bound: {cnt} states, " + ("max of (Phi*V' + 6.29 B sum p(n-1)^2)" if fac == 1 else "max of Phi*V'") + f"/scale = {worst:.2e}, (9) violated {viol}, min of step-3 ratio {d3:.3f}")
def tables():
    for dur in (30/365.25,):
        r = 1/dur; d = 1/70
        for im in (.5, 2, 10, 50):
            xi = 1/im; lo, hi = 0, r
            for _ in range(80):
                a = (lo+hi)/2; g = r-d-a; lo, hi = (a, hi) if a/d <= 1+g/(d+xi) else (lo, a)
            a1 = .01*r; g = r-d-a1; x = min(a1/d, a1/g*(1+xi/d)); print(f"section 1 table, immunity {im} y: unique up to {lo/r:.2%}; extinct for R0 < {1/(1+x):.3f}")
    q = derived(dict(A=[1.], d=[1/70], g=[r-1/70], x=[.5], a=[0.], b=[1.], t=[2*r])); print("section 5: B =", B8(q), "alpha <=", 1/70/10/B8(q), "one death in", r/(1/70/10/B8(q)))
if __name__ == "__main__": globals()[sys.argv[1]]()
