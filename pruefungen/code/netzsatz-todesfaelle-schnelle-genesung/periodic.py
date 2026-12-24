"""Search for a counterexample to (1) that does not know U. For a periodic pressure phi = j/s >= 0 (piecewise constant, 2-3 pieces) the
mean of ln s + j/s - j + h(j/e) equals mean h(phi) - mean h(e) and must be >= 0, else no U exists for that city.
modes: D (condition D), open (nu>0, eta=0, delta large, outside the theorem), ctl (susceptibles die faster: positive control)
usage: periodic.py seed batches mode"""
import sys,numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); mode=sys.argv[3]
def val(P,var,sub=40):
    """P: m x 16: log al ka ga de da dy x7 mu l period, 3 log phi, 3 log durations; scale-free score = (mean h(phi)-mean h(e))/(mean h(phi)+mean h(e))"""
    m=len(P); v=np.exp(np.clip(P[:,:10],-12,12)); al,ka,ga,de,da,dy,x7,mu,l,Tp=v.T; z=0*al
    et=np.where(var==1,x7,z) if mode=='D' else z; nu=np.where(var==2,x7,z) if mode=='D' else (x7 if mode=='open' else z)
    if mode=='ctl': da=dy=z; mx=mu+x7
    else: mx=mu
    r,rh,e=al+ka+da,ga+dy,de+et; fast=ka*(r-rh)-al*ga; one=ka*(e-rh)-al*ga; pen=0*z
    if mode in('D','open'): pen=pen+np.where(fast<=0,1-fast/(ka*r+al*ga+ka*rh),0)
    if mode=='D': pen=pen+np.where((nu>0)&(one>0),1+one/(ka*e),0)
    if mode=='open': pen=pen+np.where(one<=0,1-one/(ka*rh+al*ga+ka*e),0)
    a0=1/(r+mu); y0=al*a0/(rh+mu); z0=(ka*a0+ga*y0+nu*l)/(e+mu); Lam=(mx+nu)*l+1-de*z0
    pen=pen+np.where(Lam<=0,1,0)
    phi=np.exp(np.clip(P[:,10:13],-14,8)); d=np.exp(P[:,13:16]-P[:,13:16].max(1,keepdims=True)); d=d/d.sum(1,keepdims=True)*Tp[:,None]
    # state scaled by equilibrium: x/l, a/a0, y/y0, z/z0, 1
    A=np.zeros((3,m,5,5))
    for i in range(3):
        f=phi[:,i]/l
        A[i,:,0,0]=-(mx+nu)-f; A[i,:,0,3]=de*z0/l; A[i,:,0,4]=Lam/l; A[i,:,1,0]=f*l/a0; A[i,:,1,1]=-(r+mu); A[i,:,2,1]=rh+mu; A[i,:,2,2]=-(rh+mu)
        A[i,:,3,0]=nu*l/z0; A[i,:,3,1]=ka*a0/z0; A[i,:,3,2]=ga*y0/z0; A[i,:,3,3]=-(e+mu)
    g=np.concatenate([[0],np.geomspace(1e-5,1,sub)]); w=np.diff(g)
    ok=pen==0; sc=10+pen
    if not ok.any(): return sc
    A=A[:,ok]; dd=d[ok]; B=A[:,None]*(w[None,:,None,None,None]*dd.T[:,None,:,None,None]); G=expm(B)
    M=np.tile(np.eye(5),(ok.sum(),1,1))
    for i in range(3):
        for k in range(sub): M=G[i,k]@M
    try: st=np.linalg.solve(np.eye(4)-M[:,:4,:4],M[:,:4,4:])[:,:,0]
    except np.linalg.LinAlgError: return sc
    st=np.column_stack([st,np.ones(len(st))]); he=0
    H=lambda q:q-1-np.log(np.maximum(q,1e-300))
    for i in range(3):
        for k in range(sub):
            n=np.einsum('nij,nj->ni',G[i,k],st); he=he+w[k]*dd[:,i]*(H(st[:,1])+H(n[:,1]))/2; st=n
    hp=(H(phi[ok])*dd).sum(1); C=(hp-he)/(hp+he+1e-6*dd.sum(1)); C=np.where(np.isfinite(C)&(st[:,:4]>0).all(1),C,9); sc[ok]=C
    return sc
def known():
    """known violating example from ohne-ordnung (susceptibles die 1000 times faster): expected 0.984 and 2.359"""
    al,ka,ga,de,mu,mx=1e-7,1,1,1,1e-5,.01; r,rh,e=al+ka,ga,de; G=((e+mu)*(r+mu)*(rh+mu)-de*(ka*(rh+mu)+al*ga))/((r+mu)*(rh+mu)*mx*(e+mu)); l=G/4
    L=np.log; P=np.array([[-12,L(ka),L(ga),L(de),-12,-12,L(mx-mu),L(mu),L(l),L(60),0,L(.001),L(.001),L(50),L(5),L(5)]]); return val(P,np.array([0]),200)[0]
if __name__=='__main__':
    if mode=='ctl': print('known example: score %.4f, expected (0.984-2.359)/(0.984+2.359) = %.4f'%(known(),(.984-2.359)/(.984+2.359)))
    neg=tot=nopt=0; best=(9,None,0)
    for b in range(int(sys.argv[2])):
        m=700; var=np.full(m,b%3); P=np.column_stack([rng.normal(0,rng.choice([1.5,3]),(m,8)),rng.normal(0,3,m),rng.normal(1,3,m),rng.choice([1,3],(m,1))*rng.normal(-1,1.5,(m,3)),rng.normal(0,1.5,(m,3))])
        if mode=='ctl': P[:,6]=rng.uniform(-6,0,m); P[:,7]=P[:,6]-rng.uniform(2,9,m)
        v=val(P,var); tot+=int((v<9).sum()); neg+=int((v<-1e-3).sum())
        if b<12:
            for k in v.argsort()[:1]:
                o=minimize(lambda p:val(p[None],var[:1])[0],P[k],method='Nelder-Mead',options=dict(maxfev=500,adaptive=True)); nopt+=o.fun<-1e-3
                if o.fun<best[0]: best=(o.fun,o.x,b%3)
    fine=val(best[1][None],np.array([best[2]]),160)[0]
    print(f'{mode:4s} seed {sys.argv[1]} curves {tot} negative in screening {neg} | optimised runs ending negative {nopt} of {min(12,int(sys.argv[2]))} | smallest score {best[0]:.3e} (finer time grid {fine:.3e})',flush=True)
