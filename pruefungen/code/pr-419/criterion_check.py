"""Independent checks for Satz A of PR 419 (nothing imported from the author's programs).

Model: infectivity R0*exp(-t), protection zeta ~ Gamma(mean T, cv c), F=(R0-1)/T,
rho(w)=(1+(w T c^2)^2)^(-1/(2 c^2)).

1. identities : closed form of h(iw) against direct quadrature, and the tangent bound.
2. search     : random (k,T,R0), integer shape k.  Whenever the criterion holds, all roots of
                the characteristic polynomial must have negative real part.  Control: parameters just
                inside the instability region must show a root on the right.
3. table      : interval arithmetic (mpmath.iv).  For every c in [c0, 0.7072] the criterion holds at T=T0
                and R0=R00.  Together with the monotonicity in T (report, section 4) this covers all T>=T0.
4. admissible : T c^2 for the largest cv in the author's table, generation-time shape 1.
"""
import numpy as np, mpmath as mp
from scipy.integrate import quad
from mpmath import iv
rng=np.random.default_rng(419)

def best_w(c,T,R0):
    """largest w with w^2 <= (1-rho(w))F, by bisection (None if there is none)"""
    F=(R0-1)/T
    if (R0-1)*T*c*c<=2: return None
    r=lambda w:np.exp(-np.log1p((w*T*c*c)**2)/(2*c*c))
    lo,hi=1e-9,np.sqrt(F)
    for _ in range(100):
        m=(lo+hi)/2
        if m*m<=-np.expm1(-np.log1p((m*T*c*c)**2)/(2*c*c))*F: lo=m
        else: hi=m
    return lo,r(lo)
def crit(c,T,R0):
    b=best_w(c,T,R0)
    return b is not None and b[1]/np.sqrt(1-b[1]**2)<=b[0]

def roots(k,T,R0):
    """roots z of (1+z)*D*h(z)=0, D=(1+z/s)^k, s=k/T, i.e. of z*D+F*(1+z)*(D-1)/z.
    In u=1+z/s this is s(u-1)u^k + (F/s)(1+s(u-1))(1+u+...+u^(k-1)), which is well conditioned."""
    F=(R0-1)/T; s=k/T; p=np.zeros(k+2)           # coefficients, lowest degree first
    p[k+1]+=s; p[k]-=s
    p[:k]+=F/s*(1-s); p[1:k+1]+=F
    return (np.roots(p[::-1])-1)*s

def identities():
    worst=0
    for _ in range(20):
        k=rng.integers(1,15); T=rng.uniform(5,60); R0=rng.uniform(1.2,6); w=rng.uniform(.02,1.5); F=(R0-1)/T
        from scipy.stats import gamma
        P=lambda t:gamma.sf(t,k,scale=T/k); L=T*12
        re=sum(quad(lambda t:P(t),a,a+np.pi/w,weight='cos',wvar=w)[0] for a in np.arange(0,L,np.pi/w))
        im=-sum(quad(lambda t:P(t),a,a+np.pi/w,weight='sin',wvar=w)[0] for a in np.arange(0,L,np.pi/w))
        h=1+F*(re+1j*im)-1/(1+1j*w)
        f=(1+1j*w*T/k)**(-float(k))
        g=(w*w/(1+w*w)-F*f.imag/w)+1j*(w/(1+w*w)-F*(1-f.real)/w)
        worst=max(worst,abs(h-g)); rho=abs(f)
        assert f.imag/(1-f.real)<=rho/np.sqrt(1-rho*rho)+1e-12
    print(f'1. closed form of h(iw) vs quadrature, 20 random cases: largest difference {worst:.1e}')

def search(n=20000):
    hit=bad=0; top=-9.
    for _ in range(n):
        k=int(rng.integers(2,26)); T=np.exp(rng.uniform(np.log(5),np.log(500))); R0=1+np.exp(rng.uniform(np.log(.2),np.log(12)))
        if not crit(k**-.5,T,R0): continue
        hit+=1; m=roots(k,T,R0).real.max(); top=max(top,m*T); bad+=m>=0
    print(f'2. criterion satisfied in {hit} of {n} random cases, of these with a root in Re z>=0: {bad}; largest T*Re z = {top:.3f}')
    for k,T,R0 in ((11,50,2),(12,50,2),(36,50,3),(39,50,3),(40,50,3)):   # cv 30, 29, 16.7, 16.0, 15.8 percent
        print(f'   control k={k} (cv {100*k**-.5:.1f}%) T={T} R0={R0}: max Re z = {roots(k,T,R0).real.max():+.5f}, criterion {crit(k**-.5,T,R0)}')

def table(T0,R00,c0,n=4000,c1=.7072):
    iv.prec=80; F=(iv.mpf(R00)-1)/T0; lo=mp.mpf(c0)-mp.mpf('1e-6'); cs=[lo+(mp.mpf(c1)-lo)*i/n for i in range(n+1)]; worst=9
    for a,b in zip(cs,cs[1:]):
        w=iv.mpf(mp.mpf(best_w(float(a),T0,R00)[0])*mp.mpf('0.9975')); c2=iv.mpf([a,b])**2
        rho=iv.exp(-iv.log(1+(w*T0*c2)**2)/(2*c2))
        d1=(1-rho)*F-w*w; d2=w*w*(1-rho**2)-rho**2
        if not (d1.a>=0 and d2.a>=0): print(f'   T0={T0} R0={R00}: NOT shown at c in [{mp.nstr(a,6)},{mp.nstr(b,6)}]'); return
        worst=min(worst,float(d2.a))
    print(f'3. T0={T0}, R0={R00}: criterion proved by intervals for all c in [{c0},{c1}], {n} pieces (smallest margin in the second inequality {worst:.1e})')

if __name__=='__main__':
    identities(); search()
    for a in ((50,2,'.35'),(50,3,'.25'),(100,2,'.25')): table(*a)
    print('   control:',end=''); table(50,2,'.33')
    print('4. T*c^2 at the largest cv (percent) of the table, generation-time shape 1; exp(-t) is admissible iff T*c^2 > 1 (or =1 for c<=1)')
    for T,row in ((20,((35,33,33),(27,27,27),(17,17,17))),(50,((29,33,32),(16,22,20),(12,13,12))),(100,((18,32,22),(13,21,15),(9,11,9)))):
        print(f'   T={T}:',' | '.join(f'R0={R}: '+', '.join(f'{T*(c/100)**2:.2f}' for c in r) for R,r in zip((2,3,5),row)))
