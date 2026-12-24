"""Reviewer's own single-city test of (1): U' <= ln s + j/s - j + h(j/e) - l h(s)'.
Filters are carried as extra ODE states, U' is a complex-step derivative of U along the augmented flow.
usage: city.py seed cities regime [control]"""
import sys, warnings; import numpy as np
from scipy.linalg import expm
warnings.filterwarnings('ignore')
h=lambda q:q-1-np.log(q)
def city(rng,reg):
    """units J*=1, l=x*"""
    U=lambda w:np.exp(rng.uniform(-w,w))
    for _ in range(100000):
        w=2.5
        c=dict(mu=U(w)*np.exp(-rng.uniform(0,5)),al=U(w),ka=U(w),ga=U(w),de=U(w),da=U(w)*(rng.random()<.7),dy=U(w)*(rng.random()<.7),et=U(w)*(rng.random()<.5),nu=0.,l=U(7))
        if reg in('II','vacc','edgeII') and rng.random()<(1 if reg=='vacc' else .5): c['et']=0.; c['nu']=U(5)
        if reg=='deadly': c['da']=np.exp(rng.uniform(3,9)); c['dy']=np.exp(rng.uniform(0,9))
        if reg=='mu0': c['mu']=np.exp(rng.uniform(-20,-9))
        if reg=='few': c['l']=np.exp(rng.uniform(-16,-7))
        if reg=='many': c['l']=np.exp(rng.uniform(7,16))
        if reg=='coal12': c[rng.choice(['al','ga'])]=np.exp(rng.uniform(-14,-8))           # l1,l2 -> rho
        if c['da']+c['dy']+c['et']==0: continue
        r,rh,e=c['al']+c['ka']+c['da'],c['ga']+c['dy'],c['de']+c['et']
        if reg=='coal23':                                                                # l2,l3 -> r : (B) almost true
            g=np.exp(rng.uniform(-14,-5)); rh=r-c['al']*c['ga']/c['ka']*(1+g)
            if rh<=c['ga']: continue
            c['dy']=rh-c['ga']
        if reg in('edgeI','edgeII'):                                                     # switch I/II
            g=np.exp(rng.uniform(-16,-5))*(1 if reg=='edgeI' else -1); e=rh+c['al']*c['ga']/c['ka']*(1+g)
            if c['nu']>0: c['de']=e
            elif e<=c['de']: continue
            else: c['et']=e-c['de']
        if not c['ka']*(r-rh)>c['al']*c['ga']: continue
        kind='I' if c['ka']*(e-rh)>c['al']*c['ga'] else 'II'
        if reg in('I','edgeI') and kind!='I' or reg in('II','vacc','edgeII') and kind!='II': continue
        if kind=='I' and c['nu']>0: continue
        c.update(r=r,rh=rh,e=e,kind=kind); return build(c)
    raise SystemExit('no city '+reg)
def bis(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=(a+b)/2
        if (f(m)>0)==(fa>0): a=m
        else: b=m
    return (a+b)/2
def build(c):
    mu,al,ka,ga,de,nu,l,r,rh,e=(c[k] for k in('mu','al','ka','ga','de','nu','l','r','rh','e'))
    a,y=1/(r+mu),al/((r+mu)*(rh+mu)); z=(ka*a+ga*y+nu*l)/(e+mu)
    c['Lam']=(mu+nu)*l+1-de*z; c['eq']=np.array([l,a,y,z])
    if c['kind']=='II':
        N=lambda q:(e-q)*(r-q)*(rh-q)-de*(ka*(rh-q)+al*ga)      # N(-q)
        L=np.array([bis(N,0,rh),bis(N,rh,r),bis(N,r,r+rh+e)]); c['rt']=L
        A0=de*(ka*rh+al*ga); D=lambda q:de*(ka*(rh-q)+al*ga)      # = (e-q)(r-q)(rh-q) at a root
        cc=np.array([D(L[1])/(L[2]-L[1]),D(L[2])/(L[1]-L[2])]); c['cc']=cc
        c['w']=cc*np.array([L[2],L[1]])/A0; c['k']=l*A0/np.array([L[2],L[1]])
        o=[(1,2),(0,2),(0,1)]
        c['b']=np.array([L[i]*(r-L[i])*(rh-L[i])/((L[o[i][0]]-L[i])*(L[o[i][1]]-L[i])) for i in range(3)])
        c['ord']=0<L[0]<rh<L[1]<r<L[2] and cc[0]>=-1e-9*A0/r and cc[1]>0 and abs(c['w'].sum()-1)<1e-6
    else:
        c['eps']=1/((r+mu)*l)
        q=lambda n:r*(rh-n)*(e-n)-de*(ka*(rh-n)+al*ga)
        L=np.array([bis(q,0,rh),bis(q,rh,e)]); c['rt']=L
        c['m']=np.array([L[0]*(rh-L[0])*(e-L[0])/(L[1]-L[0]),L[1]*(rh-L[1])*(e-L[1])/(L[0]-L[1])])
        c['ord']=0<L[0]<rh<L[1]<=e and (c['m']>=0).all()
    c['lam']=c['rt']+mu
    return c
def rhs(c,st,J):
    """st: n x (4+filters); J given"""
    x,a,y,z=st[:,:4].T; mu,nu,de=c['mu'],c['nu'],c['de']
    q=x/c['l'] if c['kind']!='I' else x/c['l']+c['eps']*a/c['eq'][1]
    return np.column_stack([c['Lam']-(mu+nu)*x+de*z-J,J-(c['r']+mu)*a,c['al']*a-(c['rh']+mu)*y,c['ka']*a+c['ga']*y+nu*x-(c['e']+mu)*z]+[L*(q-st[:,4+i]) for i,L in enumerate(c['lam'])])
def clog(x): return np.log(x)
def Ufun(c,st,vp,ctl=''):
    s=st[:,0]/c['l']; e=st[:,1]/c['eq'][1]; X=st[:,4:]; mu=c['mu']
    if c['kind']=='II':
        L=c['rt']; Y=(L*X+mu)/(L+mu); U=0; mar=[]
        for i in(0,1):
            m,l,k=L[0],L[i+1],c['k'][i]
            be=l/k if k<=l else (l+m-l*m/k)/k
            q=max(1,be) if ctl!='q' else 1
            xi=1+k*(Y[:,0]-Y[:,i+1])/(l-m); M=(l*Y[:,i+1]-m*Y[:,0])/(l-m)+be*xi; d=1+be
            mar+= [xi.real,(M-s).real/M.real]
            big=(xi*np.log(xi)-xi+1)*1.5-.25*xi*np.log(xi)**2
            U=U+c['w'][i]*(np.where(xi.real>=1,h(xi),big)/q/k+(k/(l*m)*d*h(M/d) if ctl!='M' else 0))
        if c['nu']>0 and ctl!='imp': U=U+c['nu']*c['l']*(c['b']/c['lam']**2*h(X)).sum(1)
        return U,np.min(mar,0)
    ep=c['eps']; sg=s+ep*e; lo=ep+vp
    fr=sg.real<lo; t=np.where(fr,lo+0j,sg); so=t-ep*e; s1=t-ep
    lr=np.log(so/s1)
    P=-lr/ep-(np.log(e)-lr)/t-(e-1)+np.log(e)
    def cH(q):
        v=vp if q.ndim==1 else vp[:,None]
        # integral of H from 1+ep: ln(q-ep)-(q-1-ep), frozen linear below ep+vp
        return np.where(q.real>=ep+v,np.log(np.where(q.real>=ep+v,q-ep,1))-(q-1-ep),np.log(v)-(v-1)+(q-ep-v)*(1/v-1))
    U=-c['l']*h(s)
    if ctl!='P': U=U+P/(c['r']+mu)
    if ctl!='H': U=U-(cH(sg)+(c['m']/c['lam']**2*cH(X)).sum(1))/(c['r']*ep)
    return U,X.real.min(1)
def check(c,st,J,vp,ctl=''):
    dt=rhs(c,st,J); hh=1e-30; s=st[:,0]/c['l']; e=st[:,1]/c['eq'][1]
    U,mar=Ufun(c,st+1j*hh*dt,vp,ctl); dU=U.imag/hh
    parts=[np.log(s),J/s,-J,h(J/e),-(1-1/s)*dt[:,0]]
    T=sum(parts); size=1+sum(abs(q) for q in parts)+abs(dU)
    return T-dU,size,mar,U.real
def histories(c,rng,n,pieces):
    """x from: constant force for all the past, then random pieces"""
    dim=4+len(c['lam']); l=c['l']
    def mat(f):
        A=np.zeros((n,dim+1,dim+1)); I=np.arange(n)
        mu,nu=c['mu'],c['nu']
        A[:,0,0]=-(mu+nu)-f; A[:,0,3]=c['de']; A[:,0,dim]=c['Lam']; A[:,1,0]=f; A[:,1,1]=-(c['r']+mu)
        A[:,2,1]=c['al']; A[:,2,2]=-(c['rh']+mu); A[:,3,0]=nu; A[:,3,1]=c['ka']; A[:,3,2]=c['ga']; A[:,3,3]=-(c['e']+mu)
        for i,L in enumerate(c['lam']):
            A[:,4+i,0]=L/l; A[:,4+i,4+i]=-L
            if c['kind']=='I': A[:,4+i,1]=L*c['eps']/c['eq'][1]
        return A
    f=np.exp(rng.choice([1.,4.,9.],n)*rng.normal(0,1,n))/l
    A=mat(f); st=np.linalg.solve(A[:,:dim,:dim],-A[:,:dim,dim:])[:,:,0]; out=[st]
    sc=np.array([c['r']+c['mu'],c['rh']+c['mu'],c['e']+c['mu'],c['mu']+c['nu'],1/l,*c['lam']])
    for _ in range(pieces):
        f=np.where(rng.random(n)<.25,1e-12,np.exp(rng.choice([1.,4.,9.],n)*rng.normal(0,1,n)))/l
        T=np.exp(rng.uniform(-6,2,n))/rng.choice(sc,n)
        G=expm(mat(f)*T[:,None,None]); st=np.einsum('nij,nj->ni',G,np.column_stack([st,np.ones(n)]))[:,:dim]; out.append(st)
    return np.concatenate(out)
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); reg=sys.argv[3]; ctl=sys.argv[4] if len(sys.argv)>4 else ''
    tot=bad=0; worst=9; mm=9; order=0; umin=9; nI=0; sus=[]; frz=0; smin=9; emin=9
    for _ in range(int(sys.argv[2])):
        c=city(rng,reg); nI+=c['kind']=='I'; order+=not c['ord']
        st=histories(c,rng,60,6); eq=np.concatenate([c['eq'],np.full(len(c['lam']),1. if c['kind']=='II' else 1+c['eps'])])
        near=eq+(st-eq)*np.exp(-rng.uniform(0,9,len(st)))[:,None]; st=np.concatenate([st,near])
        g=(st[:,:4]>0).all(1)&np.isfinite(st).all(1)&(st[:,1]/c['eq'][1]>1e-200)&(st[:,0]/c['l']>1e-13); st=st[g]
        s=st[:,0]/c['l']; e=st[:,1]/c['eq'][1]; smin=min(smin,s.min()); emin=min(emin,e.min())
        vp=np.minimum(1,s/(1+c.get('eps',0)))*np.where(rng.random(len(s))<.5,.999,np.exp(-rng.uniform(0,4,len(s))))
        if ctl=='vp': vp=np.full(len(s),.9)
        if c['kind']=='I': frz+=int((s+c['eps']*e<c['eps']+vp).sum())
        t=1-s/np.maximum(s,vp+c.get('eps',0)*(1-e)); 
        for J in (e*np.exp(rng.normal(0,1.5,len(s))),s*e,s*e/np.maximum(1-np.clip((1-e)*t,0,.999999),1e-9),e*np.exp(rng.normal(0,8,len(s)))):
            d,z,mar,U=check(c,st,J,vp,ctl); v=d/z
            tot+=len(v); bad+=int((v<-1e-9).sum()); 
            if np.isnan(v).any(): bad+=int(np.isnan(v).sum())
            if v.min()<worst: worst=v.min()
            mm=min(mm,mar.min())
            low=U+(c['l']*h(s)+h(e)/(c['r']+c['mu']) if c['kind']=='I' else 0); umin=min(umin,(low/(1+abs(U))).min())
    print(f'{reg:7s} {ctl or "-":4s} cities {sys.argv[2]} (I: {nI}) states {tot} frozen {frz} | violations {bad} smallest {worst:.1e} | wrong order {order} | margin {mm:.1e} | lower bound U {umin:.1e} | smallest s {smin:.0e} e {emin:.0e}',flush=True)
