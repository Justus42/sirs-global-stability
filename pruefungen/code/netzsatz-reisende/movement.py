"""Statement 5, reviewer's own check. State S, I, R of every city in absolute numbers (3n variables, city sizes free), written
from the text and not from movement_exact.py. Characteristic polynomial by Faddeev-LeVerrier in exact fractions, then:
(a) a disc that contains a root for certain (radius deg*|p/p'|, exact) and lies in Re > 0;
(b) number of roots with Re > 0 by the winding number of p along the imaginary axis (exact Sturm chain)."""
from fractions import Fraction as Q
import numpy as np
def equilibrium(y,d,M):
    """x, z, beta from the given infected fractions y (gamma = 1): solve z exactly on the ring"""
    n=len(y); c=[Q(0)]*(n+1); k=Q(1); b=Q(0)                       # z_i = k z_0 + b around the ring
    for i in list(range(1,n))+[0]: k=M*k/(d+M); b=(y[i]+M*b)/(d+M)
    z=[Q(0)]*n; z[0]=b/(1-k)
    for i in range(1,n): z[i]=(y[i]+M*z[i-1])/(d+M)
    x=[1-u-v for u,v in zip(y,z)]; return x,z,[(y[i]+M*(y[i]-y[i-1]))/(x[i]*y[i]) for i in range(n)]
def jac(x,y,z,be,d,M):
    n=len(x); A=[dict() for _ in range(3*n)]
    def add(i,j,v): A[i][j]=A[i].get(j,Q(0))+v
    for i in range(n):
        dS,dI,dR=be[i]*y[i]*(1-x[i]),be[i]*x[i]*(1-y[i]),-be[i]*x[i]*y[i]        # derivatives of beta S I/(S+I+R) at size 1
        for j,v in ((i,dS),(n+i,dI),(2*n+i,dR)): add(i,j,-v); add(n+i,j,v)
        add(n+i,n+i,Q(-1)); add(2*n+i,n+i,Q(1)); add(2*n+i,2*n+i,-d); add(i,2*n+i,d)
        for k in range(3): add(k*n+i,k*n+i,-M); add(k*n+i,k*n+(i-1)%n,M)
    return A
def charpoly(A):
    N=len(A); c=[Q(1)]; B=[{i:Q(1)} for i in range(N)]
    for k in range(1,N+1):
        C=[]
        for r in A:
            o={}
            for j,v in r.items():
                for l,w in B[j].items(): o[l]=o.get(l,0)+v*w
            C.append(o)
        t=-sum(C[i].get(i,Q(0)) for i in range(N))/k; c.append(t)
        for i in range(N): C[i][i]=C[i].get(i,Q(0))+t
        B=C
    return c                                                        # highest power first
def horner(c,re,im):
    a=b=Q(0)
    for q in c: a,b=a*re-b*im+q,a*im+b*re
    return a,b
def sturm_count(c):
    """roots with Re>0 of a real polynomial without roots on the axis: Cauchy index via the Euclidean chain"""
    n=len(c)-1; P=[Q(0)]*(n+1); R=[Q(0)]*(n+1)                        # p(i w) = P(w) + i R(w)
    for k,q in enumerate(c):
        e=n-k; s=[(1,0),(0,1),(-1,0),(0,-1)][e%4]; P[k]=q*s[0]; R[k]=q*s[1]
    strip=lambda f:f[next((i for i,v in enumerate(f) if v),len(f)):]
    f,g=(strip(P),strip(R)) if n%2==0 else (strip(R),[-v for v in strip(P)])
    chain=[f,g]
    while len(chain[-1])>1:
        a,b=list(chain[-2]),chain[-1]
        while len(a)>=len(b):
            t=a[0]/b[0]; a=[a[i]-t*(b[i] if i<len(b) else 0) for i in range(1,len(a))]
        a=strip(a)
        if not a: raise SystemExit('root on the axis')
        m=max(abs(v) for v in a); chain.append([-v/m for v in a])
    sg=lambda s:[(1 if q[0]>0 else -1)*(s if (len(q)-1)%2 else 1) for q in chain]
    var=lambda v:sum(a!=b for a,b in zip(v,v[1:]))
    ind=var(sg(-1))-var(sg(1))                                        # Cauchy index of g/f on the real line
    return (n+ind)//2                                                 # orientation tested in selftest()
def selftest():
    for roots in ([1,-2,-3],[1,2,-3],[1,-2],[-1,-2],[1,2,3,-4],[-1,-2,-3,-4,5],[-1,-2,-3]):
        c=[Q(1)]
        for r in roots: c=[a-r*b for a,b in zip(c+[Q(0)],[Q(0)]+c)]
        assert sturm_count(c)==sum(r>0 for r in roots),(roots,sturm_count(c))
    c=[Q(1),Q(-2),Q(5)]; assert sturm_count(c)==2; c=[Q(1),Q(2),Q(5)]; assert sturm_count(c)==0
    print('root counter: self test passed')
def check(name,y,d,M,k=10**60):
    x,z,be=equilibrium(y,d,M); n=len(y); assert min(x+y+z+be)>0
    for i in range(n):
        J=be[i]*x[i]*y[i]; assert -J+d*z[i]+M*(x[i-1]-x[i])==0 and J-y[i]+M*(y[i-1]-y[i])==0 and y[i]-d*z[i]+M*(z[i-1]-z[i])==0
    A=jac(x,y,z,be,d,M); c=charpoly(A); F=np.array([[float(r.get(j,0)) for j in range(3*n)] for r in A]); l=np.linalg.eigvals(F); l0=l[np.argmax(l.real+1e-9*l.imag)]
    dc=[q*(len(c)-1-i) for i,q in enumerate(c[:-1])]; re,im=Q(l0.real),Q(l0.imag); rd=lambda v:Q(round(v*k),k)
    for _ in range(8):
        a,b=horner(c,re,im); u,v=horner(dc,re,im); m=u*u+v*v; qr,qi=(a*u+b*v)/m,(b*u-a*v)/m; re,im=rd(re-qr),rd(im-qi)
    a,b=horner(c,re,im); u,v=horner(dc,re,im); rad2=(len(c)-1)**2*(a*a+b*b)/(u*u+v*v)
    assert c[-1]==0                                                   # total population is conserved: one root 0
    cnt=sturm_count(c[:-1])
    print(f"{name}: root {float(re):.8f} + {float(im):.8f} i, error < 1e{int(np.log10(float(rad2)+1e-300)/2)}, certainly unstable: {re>0 and rad2<re*re}; roots with Re>0 / Re<0 (exact): {cnt} / {len(c)-2-cnt}; beta {[round(float(v),4) for v in be][:5]}",flush=True)
    return x,y,z,be
if __name__=='__main__':
    selftest(); E=lambda l:[Q(v,10**6) for v in l]
    check('control, 5 equal cities',[Q(1,700)]*5,Q(23,10000),Q(369,1000)); check('5 cities',[Q(v,10**7) for v in [209,3573,7836,8373,1677]],Q(69,100000),Q(1415,10000))
    # 20 cities: 60 variables are too many for the fractions above. Only the disc, with ball arithmetic (python-flint).
    from flint import fmpq,fmpq_mat,acb,arb,ctx
    y=E([909,3203,5836,6680,5619,3817,2217,1147,547,250,113,52,26,14,9,8,8,13,35,155]); d,M=Q(23,10000),Q(369,1000); x,z,be=equilibrium(y,d,M); assert min(x+y+z+be)>0
    A=jac(x,y,z,be,d,M); N=60; f=lambda q:fmpq(q.numerator,q.denominator); p=fmpq_mat(N,N,[f(r.get(j,Q(0))) for r in A for j in range(N)]).charpoly(); dp=p.derivative()
    l=np.linalg.eigvals(np.array([[float(r.get(j,0)) for j in range(N)] for r in A])); l0=l[np.argmax(l.real+1e-9*l.imag)]
    ctx.prec=2000; hv=lambda q,v:__import__('functools').reduce(lambda s,k:s*v+arb(q[k]),range(q.degree(),-1,-1),acb(0)); v=acb(l0.real,l0.imag)
    for _ in range(9): v=acb((v-hv(p,v)/hv(dp,v)).mid())
    rad=N*abs(hv(p,v)/hv(dp,v)); ok=bool(v.real>rad); ctx.prec=53; print('20 cities: root',v.real.mid().str(8,radius=False),'+',v.imag.mid().str(8,radius=False),'i, certainly unstable:',ok)
