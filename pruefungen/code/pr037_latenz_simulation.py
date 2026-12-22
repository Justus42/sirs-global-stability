# Aufruf: python3 -W ignore pr037_latenz_simulation.py SEED (etwa 1 Minute)
# Simulation (steif, Radau; scheitert sie an Rundung nahe 0, noch einmal in Logarithmen): Extremraten, n Staedte, R0>1 / R0=1 / R0<1; Startwerte auch nahe Rand
import numpy as np, sys, time
from scipy.integrate import solve_ivp
rng=np.random.default_rng(int(sys.argv[1]));T0=time.time()
lu=lambda a,b,s=None:10**rng.uniform(a,b,s)
def make(n,ext,target):
    W=lu(-ext/2,ext/2,(n,n))*((rng.random((n,n))<.4)|(np.roll(np.eye(n),1,1)>0))
    al,ga,de=lu(-ext/2,ext/2,n),lu(-ext/2,ext/2,n),lu(-ext,0,n);mu=lu(-ext,0,n)*(rng.random(n)<.6)
    K=W*al/((al+mu)*(ga+mu)); r=abs(np.linalg.eigvals(K)).max(); W=W*target/r
    return W,al,ga,de,mu
def rhs(W,al,ga,de,mu):
    n=len(al)
    def f(t,q):
        a,y,z=q.reshape(3,n);x=1-a-y-z
        return np.concatenate((x*(W@y)-(al+mu)*a,al*a-(ga+mu)*y,ga*y-(de+mu)*z))
    return f
def equil(W,al,ga,de,mu):
    g=(al+mu)*(ga+mu)/al;k=1+(ga+mu)/al+ga/(de+mu);y=1/k
    for _ in range(200000):
        F=W@y;yn=F/(g+k*F)
        if abs(yn/y-1).max()<1e-14: break
        y=yn
    return np.concatenate(((ga+mu)/al*y,y,ga/(de+mu)*y))
res={};fails=[]
while time.time()-T0<45:
    n=rng.integers(1,5);ext=rng.choice([1,2,4]);kind=rng.choice(["R0>1","R0=1","R0<1"])
    target={"R0>1":1+lu(-1,2),"R0=1":1.0,"R0<1":1-lu(-1.5,-.1)}[kind]
    M=make(n,ext,target);f=rhs(*M);W,al,ga,de,mu=M
    if kind=="R0>1":
        q=np.zeros((3,n));mode=rng.integers(3)
        if mode==0: q[rng.integers(2),rng.integers(n)]=lu(-6,-1)      # eine Stadt, winzige Infektion
        elif mode==1: q[2]=1-1e-3; q[1,0]=1e-3                        # fast alle immun
        else:
            p=lu(-3,0,(4,n));q=(p/p.sum(0))[1:]
        e=equil(*M)
    else:
        p=lu(-3,0,(4,n));q=(p/p.sum(0))[1:];e=np.zeros(3*n)
    slow=min((de+mu).min(),ga.min(),al.min());T=(400 if kind!="R0=1" else 1e5)/slow*(1 if kind!="R0>1" else max(1,1/(target-1)))
    s=solve_ivp(f,(0,T),q.ravel(),method="Radau",rtol=1e-8,atol=1e-14)
    if not s.success:
        fails.append((kind,s.message[:60],s.t[-1]/T,float(abs(s.y[:,-1]-e).max())))
        g_=lambda t,l:f(t,np.exp(l))*np.exp(-l)
        s=solve_ivp(g_,(0,T),np.log(np.maximum(q.ravel(),1e-20)),method="Radau",rtol=1e-8,atol=1e-10)
        print("Logarithmen:",s.success,"kleinster Wert 1e%.0f"%(s.y.min()/np.log(10)))
        s.y=np.exp(s.y)
    if not s.success: res.setdefault(kind,[]).append((np.nan,np.nan));continue
    dist=abs(s.y[:,-1]-e).max()/(e.max() if kind=="R0>1" else 1)
    neg=min(s.y.min(),(1-s.y.reshape(3,n,-1).sum(0)).min())
    # monotone Groesse
    if kind!="R0>1":
        g=(al+mu)*(ga+mu)/al;ew,ev=np.linalg.eig(W/g[:,None]);v=abs(ev[:,np.argmax(ew.real)].real)
        a,y,z=s.y.reshape(3,n,-1);m=np.maximum((a*(1+a)/((ga+mu)*v/al)[:,None]).max(0),np.maximum((y/v[:,None]).max(0),((de+mu)/(2*ga*v))[:,None]*z).max(0))
        rise=(np.diff(m)/m[:-1]).max() if (m[:-1]>1e-9).all() else (np.diff(m)[m[:-1]>1e-9]/m[:-1][m[:-1]>1e-9]).max(initial=-1)
    else: rise=-1
    res.setdefault(kind,[]).append((dist,rise,neg))
for k,v in res.items():
    d=np.array([q[0] for q in v]);print(k,"Laeufe",len(v),"fehlgeschlagen",int(np.isnan(d).sum()),"groesster Endabstand %.2e"%np.nanmax(d),"groesster rel. Anstieg des Maximums %.1e"%max(q[1] for q in v if len(q)>2),"kleinster Anteil %.1e"%min(q[2] for q in v if len(q)>2))

print("erst gescheitert:",fails)
