"""Recomputes every flagged state of city.py with 60 digits (roots, weights, P by closed form and by quadrature, U' by hand formulas)."""
import sys, numpy as np, mpmath as mp
import city as C
mp.mp.dps=60; FIX=True; f=mp.mpf
h=lambda q:q-1-mp.log(q)
def slack(c,st,J,vp):
    """exact-state version: state (x,a,y,z,filters) is taken as given, all constants recomputed"""
    g={k:f(float(c[k])) for k in('mu','al','ka','ga','de','da','dy','et','nu','l')}; mu,al,ka,ga,de,nu,l=(g[k] for k in('mu','al','ka','ga','de','nu','l'))
    r,rh,e_=al+ka+g['da'],ga+g['dy'],de+g['et']
    a0=1/(r+mu); y0=al*a0/(rh+mu); z0=(ka*a0+ga*y0+nu*l)/(e_+mu); Lam=(mu+nu)*l+1-de*z0
    x,a,y,z=(f(float(v)) for v in st[:4]); F=[f(float(v)) for v in st[4:]]; J=f(float(J)); vp=f(float(vp))
    s,e=x/l,a/a0; dx=Lam-(mu+nu)*x+de*z-J; T=mp.log(s)+J/s-J+h(J/e)-(1-1/s)*dx
    def bis(q,a,b):
        fa=q(a)
        for _ in range(220):
            m=(a+b)/2
            if (q(m)>0)==(fa>0): a=m
            else: b=m
        return (a+b)/2
    A=mp.matrix([[-(mu+nu),0,0,de],[0,-(r+mu),0,0],[0,al,-(rh+mu),0],[nu,ka,ga,-(e_+mu)]]); dv=mp.matrix([x-l,a-a0,y-y0,z-z0])
    def filt(lam,tg):      # filter as affine function of the state: exact on every bounded orbit (needs w.b=0)
        w=mp.lu_solve(A.T+lam*mp.eye(4),lam*tg); assert abs(w[1]-w[0])<mp.mpf(10)**-30*max(abs(v) for v in w)
        return (w.T*dv)[0]
    if FIX and Lam/mu-x-a-y-z<0: return None,['Q<0',Lam/mu-x-a-y-z]
    if c['kind']=='II':
        N=lambda q:(e_-q)*(r-q)*(rh-q)-de*(ka*(rh-q)+al*ga)
        L=[bis(N,f(0),rh),bis(N,rh,r),bis(N,r,r+rh+e_)]; A0=de*(ka*rh+al*ga)
        if FIX: F=[1+filt(v+mu,mp.matrix([1/l,0,0,0])) for v in L]
        D=lambda q:de*(ka*(rh-q)+al*ga); cc=[D(L[1])/(L[2]-L[1]),D(L[2])/(L[1]-L[2])]; lp=[L[2],L[1]]
        dF=[(q+mu)*(s-X) for q,X in zip(L,F)]; Y=[(q*X+mu)/(q+mu) for q,X in zip(L,F)]; dY=[q*d/(q+mu) for q,d in zip(L,dF)]
        dU=0; mar=[]
        for i in(0,1):
            m,li,w,k=L[0],L[i+1],cc[i]*lp[i]/A0,l*A0/lp[i]; be=li/k if k<=li else (li+m-li*m/k)/k; q=max(1,be); d=1+be
            xi=1+k*(Y[0]-Y[i+1])/(li-m); dxi=k*(dY[0]-dY[i+1])/(li-m)
            M=(li*Y[i+1]-m*Y[0])/(li-m)+be*xi; dM=(li*dY[i+1]-m*dY[0])/(li-m)+be*dxi
            mar+=[xi,M-s]; 
            if xi<=0 or M<=0: return None,mar
            chi2=1/xi if xi>=1 else (1-mp.log(xi)/2)**2
            dU+=w*((1-chi2)/q/k*dxi+k/(li*m)*(1-d/M)*dM)
        for i,q in enumerate(L):
            o=[v for j,v in enumerate(L) if j!=i]; b=q*(r-q)*(rh-q)/((o[0]-q)*(o[1]-q)); dU+=nu*l*b/(q+mu)**2*(1-1/F[i])*dF[i]
        return T-dU,mar
    ep=a0/l; q=lambda n:r*(rh-n)*(e_-n)-de*(ka*(rh-n)+al*ga); L=[bis(q,f(0),rh),bis(q,rh,e_)]
    m=[L[0]*(rh-L[0])*(e_-L[0])/(L[1]-L[0]),L[1]*(rh-L[1])*(e_-L[1])/(L[0]-L[1])]
    if FIX: F=[1+ep+filt(v+mu,mp.matrix([1/l,ep/a0,0,0])) for v in L]
    sg=s+ep*e; da=J-(r+mu)*a; de_=da/a0; dsg=dx/l+ep*de_
    lo=ep+vp; fr=sg<lo; t=max(sg,lo); H=lambda v:1/(max(v,lo)-ep)-1
    Pe=(1/(t-ep*e)-1)*(1-1/e); Th=0 if fr else h(e*(t-ep)/(t-ep*e))/t**2
    dU=(Pe*de_-Th*dsg)/(r+mu)-(1-1/s)*dx-(H(sg)*dsg+sum(mi/(n+mu)**2*H(X)*(n+mu)*(sg-X) for mi,n,X in zip(m,L,F)))/(r*ep)
    return T-dU,[ ]
def scale(c,st): return st
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); reg=sys.argv[3]; n=neg=tot=out=0; low=mp.inf; ex=[]
    for _ in range(int(sys.argv[2])):
        c=C.city(rng,reg); st=C.histories(c,rng,60,6); eq=np.concatenate([c['eq'],np.full(len(c['lam']),1. if c['kind']=='II' else 1+c['eps'])])
        near=eq+(st-eq)*np.exp(-rng.uniform(0,9,len(st)))[:,None]; st=np.concatenate([st,near])
        g=(st[:,:4]>0).all(1)&np.isfinite(st).all(1)&(st[:,1]/c['eq'][1]>1e-200)&(st[:,0]/c['l']>1e-13)&(st[:,:4].sum(1)<=c['Lam']/c['mu']*(1+1e-9)); out+=int((~g).sum()); st=st[g]
        s=st[:,0]/c['l']; e=st[:,1]/c['eq'][1]
        vp=np.minimum(1,s/(1+c.get('eps',0)))*np.where(rng.random(len(s))<.5,.999,np.exp(-rng.uniform(0,4,len(s))))
        t=1-s/np.maximum(s,vp+c.get('eps',0)*(1-e))
        for J in (e*np.exp(rng.normal(0,1.5,len(s))),s*e,s*e/np.maximum(1-np.clip((1-e)*t,0,.999999),1e-9),e*np.exp(rng.normal(0,8,len(s)))):
            d,z,mar,U=C.check(c,st,J,vp); v=d/z; tot+=len(v)
            for i in np.where((v<-1e-9)|np.isnan(v))[0]:
                sl,ma=slack(c,st[i],J[i],vp[i]); n+=1
                if sl is None or sl<0:
                    neg+=1; ex.append((c['kind'],float(s[i]),float(e[i]),None if sl is None else mp.nstr(sl,5),float(z[i]),[mp.nstr(q,4) for q in ma],float(c['l'])))
                elif sl/z[i]<low: low=sl/z[i]
    print(f'{reg:7s} seed {sys.argv[1]} cities {sys.argv[2]} states {tot} (dropped before test, population above Lambda/mu or underflow: {out}) flagged by double precision',n,'still negative with 60 digits',neg,'smallest normalised otherwise',mp.nstr(low,3))
    for q in ex[:8]: print('  ',q)
