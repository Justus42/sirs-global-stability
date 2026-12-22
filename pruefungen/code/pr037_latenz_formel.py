# Aufruf: python3 pr037_latenz_formel.py SEED (50 Sekunden)
# V' direkt (Gradient mal Vektorfeld) gegen die Formel; 80 Stellen; Raten 1e-6..1e6, mu auch 0
import random, sys, time
from mpmath import mp, mpf, log, lu_solve, matrix, fsum
mp.dps=80
rng=random.Random(int(sys.argv[1])); T0=time.time()
lu=lambda a,b: mpf(10)**rng.uniform(a,b)
h=lambda r:r-1-log(r)
def simplex(k,ext):
    w=[lu(-ext,0) for _ in range(k)]; s=fsum(w); return [q/s for q in w]
def balance(B,n):
    if n==1: return [mpf(1)]
    A=matrix(n,n); b=matrix(n,1)
    for i in range(n):
        for j in range(n):
            A[i,j]+= -B[j][i]
        A[i,i]+=fsum(B[i])
    for j in range(n): A[n-1,j]=1
    b[n-1]=1
    c=lu_solve(A,b); return [c[i] for i in range(n)]
maxerr=mpf(0); worst=None; cnt=0; minR=None; bad=0; smallc=None
while time.time()-T0<50:
    n=rng.choice([1,1,2,3,4]); ext=rng.choice([1,3,6])
    al=[lu(-ext,ext) for _ in range(n)];ga=[lu(-ext,ext) for _ in range(n)];de=[lu(-ext,ext) for _ in range(n)]
    mu=[mpf(0) if rng.random()<.4 else lu(-ext,ext) for _ in range(n)]
    ys=[];as_=[];zs=[];xs=[]
    for i in range(n):
        ra=(ga[i]+mu[i])/al[i]; rz=ga[i]/(de[i]+mu[i]); X=simplex(2,ext)[0]
        y=(1-X)/(1+ra+rz); ys.append(y);as_.append(ra*y);zs.append(rz*y);xs.append(X)
    W=[[mpf(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j==(i+1)%n or rng.random()<.4: W[i][j]=lu(-ext,ext)
        s=(al[i]+mu[i])*as_[i]/(xs[i]*fsum(W[i][j]*ys[j] for j in range(n)))
        W[i]=[w*s for w in W[i]]
    B=[[xs[i]*W[i][j]*ys[j] for j in range(n)] for i in range(n)]
    c=balance(B,n); assert all(q>0 for q in c)
    for i in range(n): assert abs(fsum(c[i]*B[i][j]-c[j]*B[j][i] for j in range(n)))<mpf(10)**-40*(1+c[i]*fsum(B[i]))
    for rep in range(6):
        S=[]
        for i in range(n):
            if rep<2:
                eps=lu(-8,-1); d=[eps*rng.uniform(-1,1)*min(q,mpf(1)) for q in (as_[i],ys[i],zs[i])]
                a,y,z=as_[i]+d[0],ys[i]+d[1],zs[i]+d[2]; x=1-a-y-z
                if x<=0: x,a,y,z=simplex(4,ext)
            else: x,a,y,z=simplex(4,rng.choice([1,4,12]))
            S.append((x,a,y,z))
        direct=mpf(0);form=mpf(0);scale=mpf(0)
        for i in range(n):
            x,a,y,z=S[i]; F=fsum(W[i][j]*S[j][2] for j in range(n))
            dx=mu[i]*(1-x)+de[i]*z-x*F; da=x*F-(al[i]+mu[i])*a; dy=al[i]*a-(ga[i]+mu[i])*y; dz=ga[i]*y-(de[i]+mu[i])*z
            t=[(1-xs[i]/x)*dx,(1-as_[i]/a)*da,(al[i]+mu[i]+de[i]*zs[i])/al[i]*(1-ys[i]/y)*dy, de[i]*(as_[i]+ys[i])/(de[i]+mu[i])*(1-zs[i]/z)*dz]
            direct+=c[i]*fsum(t); scale+=c[i]*fsum(abs(q) for q in t)
            sg,e,v,w=x/xs[i],a/as_[i],y/ys[i],z/zs[i]
            R=h(e/v)+(1-x)*(h(w/sg)+h(1/w))+x*h(1/sg)-as_[i]*(e/v-1)*(v/w-1)
            if R<=0: bad+=1
            form-=c[i]*fsum(B[i][j]*h(sg*S[j][2]/ys[j]/e) for j in range(n))
            form-=c[i]*mu[i]*(h(1/sg)+xs[i]*h(sg)+(1-xs[i])*h(e/v))+c[i]*de[i]*zs[i]*R
        err=abs(direct-form)/scale
        maxerr=max(maxerr,err); cnt+=1
        if direct>=0: bad+=1
print("Zustaende",cnt,"max. rel. Abweichung",mp.nstr(maxerr,3),"Verstoesse (V'>=0 oder R<=0)",bad)
