"""Independent checks of the hand proofs (theorems 1, 3, 4).
Exact: identity (3), identity (6)/(5) of todesfaelle-anteil used in theorem 3,
algebra of the lemma behind theorem 4. Floating point (hints): V' in networks
with Delta>0, the lemma at random and boundary points, eigenvalues under (6)."""
import numpy as np, sympy as sp
rng = np.random.default_rng(20261222)
A,d,g,x,a,f = sp.symbols("A d gamma xi alpha f", positive=True)
S,I,R = sp.symbols("S I R", positive=True)

def zero(e):
    n, _ = sp.fraction(sp.together(e)); return sp.expand(n) == 0

def core(death):
    """U' from the three model equations minus the claimed right-hand side.
    Unknown equilibrium parametrised by i*, all else follows."""
    al = a if death else sp.Integer(0)
    i0 = sp.symbols("i0", positive=True)
    e = d+x; r = g+d+al
    rho0 = g*i0/e; s0 = 1-i0-rho0; nu0 = d+al*i0; N0 = A/nu0; f0 = r*i0/s0; J = s0*f0
    N = S+I+R
    dS = A-S*f-d*S+x*R; dI = S*f-r*I; dR = g*I-e*R; dN = sp.expand(dS+dI+dR)
    s, i, rho = S/N, I/N, R/N; nu = A/N
    ds, di, drho = [(q*N-p*dN)/N**2 for p, q in ((S,dS),(I,dI),(R,dR))]
    sg, w, k, F, q = s/s0, i/i0, rho/rho0, f/f0, N0/N
    # h without its logarithm; the coefficients of the logarithms are compared separately
    H = lambda t: t-1
    if not death:
        M = nu-d
        dU = (1-1/sg)*ds+(1-1/w)*di+(x*rho0/g)*(1-1/k)*drho
        D = d*H(1/sg)+x*rho0*(H(1/sg)+(1-s)*(k-1)*(1/sg-1/k))+d*s0*H(sg)+M*(1/sg-1-(1-x*rho0/g)*(rho-rho0))
        logs = J-(d+x*rho0-d*s0)
    else:
        G = g+al*rho; G0 = g+al*rho0; T = N+al/g*R; T0 = N0*G0/g; dT = dN+al/g*dR
        L = dT/T; k0 = 1+(nu0-x*i0)/e; p = sp.symbols("p")     # p = value of rho_0(S), arbitrary
        dU = (1-1/sg)*ds+(1-1/w)*di+(al*(rho-rho0)+x*rho0*(1-rho0/rho))/G*drho \
             + nu0/al*(1/N0-1/N)*dN + nu0*G0/(e*al)*(1/T0-1/T)*dT + k0*(rho0-p)/T*dT
        D = nu0*(H(1/sg)+(1-s)*(q-1)*(1/sg-1/q))+x*rho0*(H(1/sg)+(1-s)*(k-1)*(1/sg-1/k)) \
            + d*s0*H(sg)+d*nu0*(1-s0)/(al*i0)*(q-1)**2/q+k0*L*(p-rho)
        logs = J-(nu0+x*rho0-d*s0)
    # J[(F-lnF)-(w-ln w)]-J h(sg F/w) : logs of F and w cancel, ln(sg) remains with factor J
    return dU-(J*(F-w)-J*(sg*F/w-1)-D), logs

# numerics --------------------------------------------------------------
def network(n, death, DeltaOn=True):
    lu = lambda lo, hi, m=n: np.exp(rng.uniform(np.log(lo), np.log(hi), m))
    return dict(A=lu(.05,20), d=lu(.05,5), g=lu(.05,20), x=lu(.02,20), a=lu(.001,30)*death, b=lu(.1,30), t=lu(.1,3), D=rng.uniform(0,.95,n)*DeltaOn)
def What(p, N):
    n = len(N); c = (1-p["D"])*p["b"]*N
    return (p["b"]*p["t"])[:,None]*(np.diag(p["D"])+np.outer(1-p["D"], c)/c.sum())
def equil(p):
    e = p["d"]+p["x"]; r = p["g"]+p["d"]+p["a"]; N = p["A"]/p["d"]; i = np.full(len(N), .3)
    for _ in range(200000):
        ff = What(p,N)@i; j = ff/(r+(1+p["g"]/e)*ff); M = p["A"]/(p["d"]+p["a"]*j)
        if np.abs(j-i).max()+np.abs(M/N-1).max() < 1e-15: break
        i, N = j, .5*N+.5*M
    return i, N
def rhs(p, y):
    S,I,R = y; N = S+I+R; ff = What(p,N)@(I/N)
    return np.array([p["A"]-S*ff-p["d"]*S+p["x"]*R, S*ff-(p["g"]+p["d"]+p["a"])*I, p["g"]*I-(p["d"]+p["x"])*R]), ff

if __name__ == "__main__":
    for death in (False, True):
        e, l = core(death)
        pts = 0
        print("death" if death else "no death", "identity exact:", zero(e), "| log coefficients:", zero(l))
    e, l = core(True); print("control, wrong coefficient detected:", not zero(e+sp.Rational(1,1000)*(S/(S+I+R)-1)))

    # theorem 3: estimate of the second bracket, and lemma algebra of theorem 4
    u,k,s = sp.symbols("u k s", positive=True)      # u = 1/sqrt(sigma)
    print("bracket identity:", sp.expand((k-1)*(u**2-1/k)-((k*u-1)**2/k-(1-u)**2)) == 0)
    K,Rj,aa,qq,X,ka,r = sp.symbols("K R a q x kappa r", positive=True)
    k1 = 1/(1+X**2); k2 = 1/(1+ka**2*X**2); w_ = d*X
    Z = sp.I*w_+K*Rj*(1+aa/(1+sp.I*X)+qq/(1+sp.I*ka*X)); num = r+K*aa/(1+sp.I*X)
    Xr = K*Rj*(1+aa*k1+qq*k2); Y = w_-K*Rj*aa*k1*X-K*Rj*qq*k2*ka*X
    Zc = -sp.I*w_+K*Rj*(1+aa/(1-sp.I*X)+qq/(1-sp.I*ka*X)); numc = r+K*aa/(1-sp.I*X)
    lhs = (Z+r)*(Zc+r)-(num*(Zc+r)+numc*(Z+r))/2
    print("(8) exact:", sp.simplify(sp.together(lhs-((Xr+r)*(Xr-K*aa*k1)+Y*(Y+K*aa*k1*X)))) == 0)
    D_ = (1-Rj)*aa/Rj
    print("step 2 equivalence exact:", sp.simplify((1+qq*k2-D_*k1-X**2*(D_*k1-qq*ka*k2))*(1/k1)*k1-(1+qq*k2*(1+ka*X**2)-D_)) == 0)

    h = lambda t: t-1-np.log(t)
    worst = 0; cnt = 0
    for tr in range(300):
        n = rng.integers(2,5); p = network(n, 1); i0, N0 = equil(p)
        if i0.min() < 1e-6: continue
        e = p["d"]+p["x"]; r = p["g"]+p["d"]+p["a"]; rh0 = p["g"]*i0/e; s0 = 1-i0-rh0
        W0 = What(p,N0); f0 = W0@i0
        if np.abs(s0*f0/(r*i0)-1).max() > 1e-10: continue
        B0 = s0[:,None]*W0*i0[None,:]
        Lp = np.diag(B0.sum(1))-B0.T; c = np.linalg.svd(Lp)[2][-1]; c = c/c.sum(); beta = c[:,None]*B0
        nu0 = p["d"]+p["a"]*i0; J = s0*f0; k0 = 1+(nu0-p["x"]*i0)/e
        for _ in range(100):
            fr = rng.dirichlet(np.ones(3)*rng.choice([.2,1,5]), n).T+1e-9; fr /= fr.sum(0); N = N0*np.exp(rng.normal(0,.7,n))
            y = fr*N; dy, ff = rhs(p,y); dN = dy.sum(0); s,i,rho = fr
            ds,di,drho = (dy*N-y*dN)/N**2
            T = N+p["a"]/p["g"]*y[2]; G0 = p["g"]+p["a"]*rh0; T0 = N0*G0/p["g"]; dT = dN+p["a"]/p["g"]*dy[2]
            rz = np.where(T*e > p["A"], p["g"]*(p["A"]-p["d"]*T)/(p["a"]*(e*T-p["A"]+1e-300)), 1); rz = np.clip(rz,0,1)
            terms = np.array([(1-s0/s)*ds,(1-i0/i)*di,(p["a"]*(rho-rh0)+p["x"]*rh0*(1-rh0/rho))/(p["g"]+p["a"]*rho)*drho,
                  nu0/p["a"]*(1/N0-1/N)*dN, nu0*G0/(e*p["a"])*(1/T0-1/T)*dT, k0*(rh0-rz)/T*dT])
            dV = (c*terms.sum(0)).sum()
            sg,w,k,q = s/s0,i/i0,rho/rh0,N0/N
            kl = k0*dT/T*(rz-rho); assert kl.min() > -1e-9*(1+abs(kl).max())
            D = nu0*(h(1/sg)+(1-s)*(q-1)*(1/sg-1/q))+p["x"]*rh0*(h(1/sg)+(1-s)*(k-1)*(1/sg-1/k))+p["d"]*s0*h(sg)+p["d"]*nu0*(1-s0)/(p["a"]*i0)*(q-1)**2/q+kl
            eta = What(p,N)/W0-1; qm = sg[:,None]*w[None,:]/w[:,None]
            claim = -(beta*h(qm)).sum()-(c*D).sum()+(beta*eta*((w[None,:]-1)-(qm-1))).sum()
            scale = np.abs(c*terms).sum()+(beta*h(qm)).sum()+(c*abs(D)).sum()
            worst = max(worst, abs(dV-claim)/scale); cnt += 1
    print(f"V' formula of theorem 3 with N-dependent contacts, Delta>0: {cnt} states, worst relative error {worst:.1e}")

    def ReG(K,R_,a_,q_,ka,d_,X):
        r_ = d_*(1+a_)+q_*d_/ka; L = 1j*d_*X
        return (r_+K*a_/(1+1j*X))/(L+K*R_*(1+a_/(1+1j*X)+q_/(1+1j*ka*X))+r_)
    m = 4_000_000; lu = lambda lo,hi: np.exp(rng.uniform(np.log(lo),np.log(hi),m))
    a_,q_,ka,X,K_ = lu(1e-3,1e4),lu(1e-3,1e4),rng.uniform(1e-3,1,m),lu(1e-3,1e3),lu(1e-4,1e4)
    edge = a_/(1+a_+q_); R_ = edge*np.where(rng.random(m)<.5,1,lu(1,100))
    G = ReG(K_,R_,a_,q_,ka,1.,X); bad = (G.real>1+1e-12).sum()
    G2 = ReG(K_,edge*rng.uniform(.05,.9,m),a_,q_,ka,1.,X)
    print(f"lemma: {m} points, max Re G = {G.real.max():.15f}, violations {bad}; control below (6): {(G2.real>1).mean():.2%} violated")

    # eigenvalues of the model itself under (6), Delta=0
    def jac(p,y):
        y = np.concatenate(y); n = len(y)//3; Jm = np.zeros((3*n,3*n))
        for k_ in range(3*n):
            z = y.astype(complex); z[k_] += 1e-30j; Jm[:,k_] = np.concatenate(rhs(p,z.reshape(3,n))[0]).imag/1e-30
        return Jm
    top = -9; cnt = 0
    while cnt < 3000:
        n = rng.integers(2,5); p = network(n,1,False); p["a"] = np.exp(rng.uniform(-3,7,n)); r = p["g"]+p["d"]+p["a"]
        if rng.random()<.3: p["x"] = np.zeros(n)
        aj = p["a"]/p["d"]; cj = 1+aj+p["g"]/(p["d"]+p["x"])
        Rj = aj/cj*np.exp(np.where(rng.random(n)<.5,0,rng.uniform(0,2,n))); p["t"] = Rj*r/p["b"]
        mj = p["b"]*p["A"]/p["d"]
        if (mj*Rj).sum()/mj.sum() <= 1.0001: continue
        Hf = lambda ph: (mj*(Rj*(1+aj*ph)/(1+cj*Rj*ph)-1)).sum()
        lo,hi = 0.,1.
        while Hf(hi)>0: hi *= 2
        for _ in range(200): mid=(lo+hi)/2; lo,hi = (mid,hi) if Hf(mid)>0 else (lo,mid)
        N00 = p["A"]/p["d"]; I_ = N00*Rj*lo/(1+cj*Rj*lo); R2 = p["g"]*I_/(p["d"]+p["x"]); y = np.array([N00-cj*I_,I_,R2])
        ev = np.linalg.eigvals(jac(p,y)).real.max()/p["d"].min(); top = max(top,ev); cnt += 1
    print(f"eigenvalues under (6), {cnt} networks, half of the groups on the boundary, also xi=0: largest Re/min d = {top:.2e}")
    for nm,v in {"W":((1,80),(1,10),(5,5),(4,4),(20,500),(400,400),(13/40,1)),"W'":((19511,117039),(1,1),(1,50),(2,1),(200,2000),(1500,1500),(.4,1)),"B":((1,7),(1,1),(1,1),(3,3),(0,50),(40,40),(.1,1)),"T":((1023,2332,195),(1,1,1),(2,5,100),(1,4,1),(0,50,0),(202,)*3,(3/101,14/101,1))}.items():
        A_,d_,g_,x_,al_,b_,t_ = map(np.array,v); print("  (6)", nm, (b_*t_/(g_+d_+al_)*(1+al_/d_+g_/(d_+x_)) >= al_/d_).tolist())
