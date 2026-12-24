"""How small can k be? Slow limit (SATZ.md, section 2), unit = one city M followed by nc cities C, ring of n units.
M: zeta' = a(1-p) + b(1-v), zeta = p(beta+(1-beta)phi), v = p phi, k = a(1-beta)/(b beta).   C: P' = c(1 - P phi), output P phi.   Period 1.
For fixed n the program minimises k over a, beta and all c by a quasi-Newton method; the wave itself is solved by Newton's method.
Floating point, local minima only, no proof.   usage: search.py NC SECONDS   (table)  |  search.py free   (minima with free ring length)"""
import sys, time
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import numpy as np
from scipy.linalg import lu_factor, lu_solve
def trig(N,x):   # interpolation matrix from i/N to points x (N odd)
    y=np.pi*(x[:,None]-np.arange(N)[None,:]/N); s=np.sin(y); near=np.abs(s)<1e-13
    s=np.where(near,1,s); return np.where(near,1.,np.sin(N*y)/(N*s))
class Grid:
    def __init__(g,N,eps=1.,c=.5):   # cluster at t=c, density 1/eps
        g.N=N; g.eps=eps; g.c=c; s=np.arange(N)/N; g.s=s
        g.t=g.tm(s); y=np.pi*(s-.5); g.dt=eps/(np.cos(y)**2+eps**2*np.sin(y)**2)
        k=np.fft.fftfreq(N,1/N); D=np.real(np.fft.ifft(2j*np.pi*k[:,None]*np.fft.fft(np.eye(N),axis=0),axis=0))
        g.D=D/g.dt[:,None]; g.w=g.dt/N
    def tm(g,s): y=np.pi*(s-.5); return g.c+np.arctan2(g.eps*np.sin(y),np.cos(y))/np.pi
    def inv(g,t):
        x=(t-g.c+.5)%1-.5; return .5+np.arctan2(np.sin(np.pi*x),g.eps*np.cos(np.pi*x))/np.pi
    def shiftm(g,d): return trig(g.N,g.inv(g.t+d))
    def lin(g,a,src): lu=lu_factor(g.D+np.diag(a)); return lu_solve(lu,np.full(g.N,src)),lu
def regrid(G,u,N,eps):
    tt=np.linspace(0,1,8001)[:-1]; v=trig(G.N,G.inv(tt))@u; dv=(np.roll(v,-1)-np.roll(v,1)); c=tt[np.argmax(np.abs(dv))]
    H=Grid(N,eps,c); return H,trig(G.N,G.inv(H.t))@u
def tail(G,u): h=np.abs(np.fft.fft(u)); return h[G.N//2-4:G.N//2].max()/h.max()
def M_city(G,u,a,b,be,jac=True):
    f=np.exp(u); q=be+(1-be)*f; g=(a+b*f)/q; z,lu=G.lin(g,a+b); v=z*f/q
    xb=lu_solve(lu,1-z*f/q)/z          # d ln v / d b
    if not jac: return np.log(v),z,None,xb
    dg=(b*f*q-(a+b*f)*(1-be)*f)/q**2
    J=lu_solve(lu,-np.diag(z*dg))/z[:,None]; J[np.diag_indices(G.N)]+=be/q
    return np.log(v),z,J,xb
def C_city(G,u,c,e,jac=True):
    f=np.exp(u); P,lu=G.lin(c*f+e,c+e)
    if not jac: return u+np.log(P),P,None
    J=lu_solve(lu,-np.diag(P*c*f))/P[:,None]; J[np.diag_indices(G.N)]+=1
    return u+np.log(P),P,J
def split(spec,q):
    i=1; out=[]
    for ch in spec:
        if ch=='M': out.append(('M',np.exp(q[i]),np.exp(q[i+1]))); i+=2
        else: out.append(('C',np.exp(q[i]),0.)); i+=1
    return out
def comp(G,u,kap,spec,q,jac=True):
    x=u; J=None; xk=np.zeros(G.N)
    for ty,p1,p2 in split(spec,q):
        if ty=='M':
            fac=p1*(1-p2)/p2; x,_,Jc,xb=M_city(G,x,p1,kap*fac,p2,jac); xb=xb*fac
        else: x,_,Jc=C_city(G,x,p1,0.,jac); xb=0
        if jac: J=Jc if J is None else Jc@J; xk=Jc@xk+xb
    return x,J,xk
def sol_free(G,u,d,kap,spec,q,tol=1e-9,it=10):
    N=G.N
    for i in range(it):
        x,J,xk=comp(G,u,kap,spec,q); S=G.shiftm(d); r=S@x-u; du=G.D@u
        if not np.all(np.isfinite(J)): return None
        A=np.zeros((N+2,)*2); A[:N,:N]=S@J-np.eye(N); A[:N,N]=S@(G.D@x); A[:N,N+1]=S@xk
        A[N,:N]=du/np.abs(du).max()*G.w*N/10; A[N+1,:N]=2*u*G.w
        lu=lu_factor(A); s=lu_solve(lu,np.r_[r,0,G.w@(u*u)-q[0]]); n=np.abs(s[:N]).max(); ff=min(1,.5/n)
        if not np.isfinite(n) or n>30: return None
        u=u-ff*s[:N]; d-=ff*s[N]; kap-=ff*s[N+1]
        if n<tol: break
        if i>4 and n>1e-2: return None
    else: return None
    if kap<=0: return None
    ek=np.zeros(N+2); ek[-1]=1; lam=lu_solve(lu,ek,trans=1); g=np.zeros(len(q)); h=1e-5; g[0]=lam[-1]
    y=S.T@lam[:N]
    for j in range(1,len(q)):
        q2=q.copy(); q2[j]+=h; q3=q.copy(); q3[j]-=h
        g[j]=-y@(comp(G,u,kap,spec,q2,False)[0]-comp(G,u,kap,spec,q3,False)[0])/(2*h)
    return u,d,kap,g/kap
def sol(G,u,d,kap,spec,q,tol=1e-9,it=12):
    N=G.N; S=G.shiftm(d)
    for i in range(it):
        x,J,xk=comp(G,u,kap,spec,q); r=S@x-u; du=G.D@u
        if not np.all(np.isfinite(J)): return None
        A=np.zeros((N+1,)*2); A[:N,:N]=S@J-np.eye(N); A[:N,N]=S@xk; A[N,:N]=du/np.abs(du).max()*G.w*N/10
        lu=lu_factor(A); s=lu_solve(lu,np.r_[r,0]); n=np.abs(s[:N]).max(); ff=min(1,.5/n)
        if not np.isfinite(n) or n>30: return None
        u=u-ff*s[:N]; kap-=ff*s[N]
        if n<tol: break
        if i>5 and n>1e-2: return None
    else: return None
    if kap<=0: return None
    ek=np.zeros(N+1); ek[-1]=1; y=S.T@lu_solve(lu,ek,trans=1)[:N]; g=np.zeros(len(q)); h=1e-5
    for j in range(1,len(q)):
        q2=q.copy(); q2[j]+=h; q3=q.copy(); q3[j]-=h
        g[j]=-y@(comp(G,u,kap,spec,q2,False)[0]-comp(G,u,kap,spec,q3,False)[0])/(2*h)
    return u,kap,g/kap
def refit(G,u,d,kap,spec,q):
    best=None
    for N in range(max(151,G.N-50),452,50):
        for eps in (.5,.3,.2,.12,.07,.04,.025):
            H,w=regrid(G,u,N,eps); tl=tail(H,w)
            if best is None or tl<best[0]: best=(tl,H,w)
        if best[0]<3e-7: break
    return best[1],sol(best[1],best[2],d,kap,spec,q)
def opt(G,u,d,kap,spec,q,tmax,gtol=1e-3):
    t0=time.time(); G,r=refit(G,u,d,kap,spec,q)
    if r is None: return None
    u,kap,g=r; n=len(q); H=np.eye(n)*.3
    while time.time()-t0<tmax and np.abs(g).max()>gtol:
        p=H@g; t=min(1,.3/np.abs(p).max())
        while t>1e-6:
            r=sol(G,u,d,kap*np.exp(t*(p@g)*.5),spec,q+t*p)
            if r is not None and np.log(r[1]/kap)>1e-4*t*(p@g) and np.abs(r[0]-u).max()<1.5: break
            t/=2.5
        else: break
        dq=t*p; y=-(r[2]-g); q=q+dq; u,kap,g=r
        if dq@y>1e-12:
            rho=1/(dq@y); I=np.eye(n); H=(I-rho*np.outer(dq,y))@H@(I-rho*np.outer(y,dq))+rho*np.outer(dq,dq)
        if tail(G,u)>1e-6:
            G2,r=refit(G,u,d,kap,spec,q)
            if r is None: break
            G=G2; u,kap,g=r
    return G,u,kap,q,np.abs(g).max()

if __name__ == "__main__":
    def load(nc):
        z = np.load(f'results/search_start_{nc}.npz'); q = z['q']
        return Grid(int(z['N']), float(z['eps']), float(z['c'])), z['u'], float(z['d']), float(z['kap']), np.array([q[3], q[0], q[1]] + [q[2]-np.log(nc)]*nc)
    if sys.argv[1] == 'free':        # stored minima: solve again, show that the derivatives of ln k vanish
        for nc in (1, 2, 6, 12):
            G, u, d, kap, q = load(nc); u, d, kap, g = sol_free(G, u, d, kap, 'M'+'C'*nc, q)
            print(f"M C^{nc}: k {1/kap:.1f}  n {1/d:.0f}  a {np.exp(q[1]):.2f} beta {np.exp(q[2]):.4f} sum c {np.exp(q[3:]).sum():.3f}  largest derivative of ln k {np.abs(g).max():.0e}  tail {tail(G, u):.0e}")
        sys.exit()
    nc = int(sys.argv[1]); limit = float(sys.argv[2]); spec = 'M'+'C'*nc; G, u, d, kap, q = load(nc); n = 1/d; t0 = time.time(); step = 1.12
    tg = [t for t in (1000, 800, 600, 500, 400, 300, 250, 220, 200, 190, 180, 175) if t < n]; cur = (G, u, kap, q)
    while tg and time.time()-t0 < limit:
        nn = max(tg[0], n/step); r = opt(cur[0], cur[1], 1/nn, cur[2]*.9, spec, cur[3], 12, 1e-3 if nn == tg[0] else 3e-2)
        if r is None:
            step = 1+(step-1)/2
            if step < 1.003: print(f'no wave found below n = {n:.1f}'); break
            continue
        cur = r[:4]; n = nn
        if n == tg[0]:
            print(f"M C^{nc}  n {n}  cities {n*(nc+1)}  k {1/cur[2]:.5g}  derivative {r[4]:.0e}  tail {tail(cur[0], cur[1]):.0e}  phi {np.exp(cur[1].min()):.1e} .. {np.exp(cur[1].max()):.2f}  a {np.exp(cur[3][1]):.3g} beta {np.exp(cur[3][2]):.2g}", flush=True); tg = tg[1:]
