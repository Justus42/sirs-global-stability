"""Exact check of the V' formulas (parts A, B, C of erweiterung/SATZ.md) in rational arithmetic, whole networks of 1-4 cities.

Logarithms are kept as formal symbols; their coefficients must cancel. Usage: python3 exact.py [seed]"""
import random, sys
from fractions import Fraction as F
from collections import defaultdict
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def rat(lo=1,hi=30): return F(rnd.randint(lo,hi),rnd.randint(1,30))
def balance(m):                       # c with equal row and column sums of diag(c) m
    n=len(m); A=[[ (m[j][i] if j!=i else F(0))-(sum(m[i][k] for k in range(n) if k!=i) if i==j else 0) for j in range(n)] for i in range(n)]
    c=[None]*n; c[n-1]=F(1)
    M=[A[i][:n-1]+[-A[i][n-1]] for i in range(n-1)]
    for p in range(n-1):
        q=next(r for r in range(p,n-1) if M[r][p]!=0); M[p],M[q]=M[q],M[p]
        M[p]=[v/M[p][p] for v in M[p]]
        for r in range(n-1):
            if r!=p: M[r]=[a-M[r][p]*b for a,b in zip(M[r],M[p])]
    for i in range(n-1): c[i]=M[i][n-1]
    assert all(v>0 for v in c); return c
class L:                           # rational part + formal logarithms
    def __init__(s): s.r=F(0); s.l=defaultdict(F)
    def h(s,w,num,den):            # add w*h(prod num / prod den); entries (name, value)
        v=F(1)
        for k,x in num: v*=x; s.l[k]-=w
        for k,x in den: v/=x; s.l[k]+=w
        s.r+=w*(v-1)
def test(n,mod,mu0=False,perturb=False):
    R=range(n); al=[rat() for _ in R]; ga=[rat() for _ in R]; de=[rat() for _ in R]
    mu=[F(0) if mu0 else rat() for _ in R]; ka=[F(0) if mod!='C' else rat(0) for _ in R]
    WI=[[rat() if (rnd.random()<.6 or j==(i+1)%n) else F(0) for j in R] for i in R]
    WA=[[rat() if mod=='C' and rnd.random()<.6 else F(0) for j in R] for i in R]
    if mod=='A':
        a=[F(0)]*n; y=[rat() for _ in R]; z=[ga[i]*y[i]/(de[i]+mu[i]) for i in R]
    else:
        a=[rat() for _ in R]; y=[al[i]*a[i]/(ga[i]+mu[i]) for i in R]; z=[(ka[i]*a[i]+ga[i]*y[i])/(de[i]+mu[i]) for i in R]
    for i in R:                    # scale to a sum < 1
        t=F(rnd.randint(1,40),41)/(a[i]+y[i]+z[i]); a[i]*=t;y[i]*=t;z[i]*=t
    x=[1-a[i]-y[i]-z[i] for i in R]
    r=[al[i]+ka[i]+mu[i] for i in R]
    inflow=[(ga[i]+mu[i])*y[i] if mod=='A' else r[i]*a[i] for i in R]
    for i in R:
        f=sum(WA[i][j]*a[j]+WI[i][j]*y[j] for j in R); t=inflow[i]/(x[i]*f)
        WA[i]=[w*t for w in WA[i]]; WI[i]=[w*t for w in WI[i]]
    # state
    X=[];Aa=[];Y=[];Z=[]
    for i in R:
        g=[rat(),F(0) if mod=='A' else rat(),rat(),rat()]; s=sum(g); X.append(g[0]/s);Aa.append(g[1]/s);Y.append(g[2]/s);Z.append(g[3]/s)
    f=[sum(WA[i][j]*Aa[j]+WI[i][j]*Y[j] for j in R) for i in R]
    dx=[mu[i]*(1-X[i])+de[i]*Z[i]-X[i]*f[i] for i in R]
    if mod=='A': da=[F(0)]*n; dy=[X[i]*f[i]-(ga[i]+mu[i])*Y[i] for i in R]; dz=[ga[i]*Y[i]-(de[i]+mu[i])*Z[i] for i in R]
    else:
        da=[X[i]*f[i]-r[i]*Aa[i] for i in R]; dy=[al[i]*Aa[i]-(ga[i]+mu[i])*Y[i] for i in R]; dz=[ka[i]*Aa[i]+ga[i]*Y[i]-(de[i]+mu[i])*Z[i] for i in R]
    assert all(dx[i]+da[i]+dy[i]+dz[i]==0 for i in R)
    m=[[x[i]*(WA[i][j]*a[j]+WI[i][j]*y[j]) for j in R] for i in R]; c=balance(m) if n>1 else [rat()]
    bA=[[c[i]*x[i]*WA[i][j]*a[j] for j in R] for i in R]; bI=[[c[i]*x[i]*WI[i][j]*y[j] for j in R] for i in R]
    B=[sum(bA[i])+sum(bI[i]) for i in R]; assert all(sum(bA[i][j]+bI[i][j] for i in R)==B[j] for j in R)
    D=[c[i]*de[i]*z[i] for i in R]; assert all(B[i]==c[i]*mu[i]*(1-x[i])+D[i] for i in R)
    q=[sum(bI[i][j] for i in R)/B[j] for j in R]; M=[a[i]+y[i] for i in R]
    p=[ka[i]*a[i]/(ka[i]*a[i]+ga[i]*y[i]) for i in R]; k=[a[i]-p[i]*M[i] for i in R]
    th=[k[i]/M[i] for i in R]; assert all((th[i]>=0)==(ka[i]<=ga[i]) for i in R)
    if mod=='B': assert all(q[i]==1 and 0<th[i]<1 for i in R)
    s=[X[i]/x[i] for i in R]; v=[Y[i]/y[i] for i in R]; u=[Z[i]/z[i] for i in R]; e=[Aa[i]/a[i] if mod!='A' else None for i in R]
    G=lambda st,d:(1-1/st)*d
    dV=F(0)
    for i in R:
        dV+=c[i]*G(s[i],dx[i])
        if mod=='A': dV+=c[i]*G(v[i],dy[i])+c[i]*de[i]*y[i]/(de[i]+mu[i])*G(u[i],dz[i])
        else: dV+=c[i]*G(e[i],da[i])+(q[i]*B[i]+D[i]*k[i])/((ga[i]+mu[i])*y[i])*G(v[i],dy[i])+D[i]*M[i]/((de[i]+mu[i])*z[i])*G(u[i],dz[i])
    S=lambda i:(('s',i),s[i]); V=lambda i:(('v',i),v[i]); U=lambda i:(('u',i),u[i]); E=lambda i:(('e',i),e[i])
    o=L()
    for i in R:
        for j in R:
            if mod=='A': o.h(-bI[i][j],[S(i),V(j)],[V(i)])
            else: o.h(-bA[i][j],[S(i),E(j)],[E(i)]); o.h(-bI[i][j],[S(i),V(j)],[E(i)])
        o.h(-c[i]*mu[i],[],[S(i)]); o.h(-c[i]*mu[i]*x[i],[S(i)],[])
        o.h(-D[i]*(1-X[i]),[U(i)],[S(i)]); o.h(-D[i]*(1-X[i]),[],[U(i)]); o.h(-D[i]*X[i],[],[S(i)])
        if mod!='A':
            o.h(-(B[i]-D[i])*q[i],[E(i)],[V(i)]); o.h(-D[i]*q[i],[E(i)],[V(i)])
            rho=e[i]/v[i]; tau=v[i]/u[i]; o.r+=D[i]*k[i]*(rho-1)*(tau-1)
            g=(1-X[i])/u[i]+X[i]/s[i]-1; assert g==a[i]*(rho*tau-1)+y[i]*(tau-1)
    ok = o.r==dV+(F(1,1000) if perturb else 0) and all(w==0 for w in o.l.values())
    return ok
for mod in 'ABC':
    for n in (1,2,3,4):
        print(mod,n,all(test(n,mod,mu0=(t%4==0)) for t in range(60)))
print('control (perturbed, must be False):',test(2,'C',perturb=True))
