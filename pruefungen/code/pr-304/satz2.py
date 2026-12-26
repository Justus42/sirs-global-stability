# Theorem 2 with exact pulses in high precision: G=j/i after three pulses, then exact monodromy of the ring of m cities.
from mpmath import mp, mpf, exp, matrix, eig, log, findroot
import random, itertools
mp.dps=700
def pause(v,d,c):   # v=(i,r) linear flow
    i,r=v; e,f=exp(-c*d),exp(-d); return (i*e, r*f+i*c/(c-1)*(f-e))
def periodic(zs,ds,T,c,n=8):
    i,r=mpf(0),mpf(0)
    gaps=[ds[0],ds[1],T-ds[0]-ds[1]]
    for _ in range(n):
        for z,d in zip(zs,gaps):
            s=1-i-r; i=i+s*(1-exp(-z)); i,r=pause((i,r),d,c)
    return i,r          # just before pulse 1
def G(zs,ds,T,c):
    """gains G_j of pulse j on ln i after pulse 3 within the same period, and state"""
    gaps=[ds[0],ds[1]]; st=periodic(zs,ds,T,c); i,r=st; out=[]; 
    pert=[]                       # list of (di,dr) per source pulse
    for k,z in enumerate(zs):
        s=1-i-r; e=exp(-z)
        pert=[(a-(a+b)*(1-e),b) for a,b in pert]      # i+=s(1-e), ds=-(a+b)
        pert.append((s*z*e,mpf(0))); i=i+s*(1-e)
        if k<2:
            i,r=pause((i,r),gaps[k],c); pert=[pause(p,gaps[k],c) for p in pert]
    return [p[0]/i for p in pert],i,r
if __name__=="__main__":
    for c in (mpf('2'),mpf('2.05'),mpf('2.2'),mpf('2.5'),mpf(3),mpf(6)):
        best=None
        for d2 in ([mpf(x) for x in (3,5,8,12,20,40,70)]):
            z1,z2,d1=mpf(1),mpf(8)*mpf(30),mpf('0.7')
            T=d1+d2+mpf(300)
            i,r=periodic([z1,z2,mpf(0)],[d1,d2],T,c)
            # third pulse: z=P/s, from p after pause
            g0,_,_=G([z1,z2,mpf(10)**-600],[d1,d2],T,c)
            # P=-p at pulse 3 from finite computation
            i0,r0=mpf(0),mpf(0); j=rho=mpf(0)
            for z,d in ((z1,d1),(z2,d2)):
                s=1-i0-r0; p=j+rho; e=exp(-z); p=e*(p+s*z); i0+=s*(1-e); j=p-rho; i0,r0=pause((i0,r0),d,c); j,rho=pause((j,rho),d,c)
            z3=-(j+rho)/(1-i0-r0)
            if z3<=0: continue
            g,_,_=G([z1,z2,z3],[d1,d2],T,c); ex=sum(g)-1
            if best is None or ex>best[0]: best=(ex,d2,z3,g,d1)
        if best is None: print("g/w",c,"no"); continue
        ex,d2,z3,g,d1=best
        out=f"g/w={mp.nstr(c,4)}: G-1={mp.nstr(ex,4)} pause2={mp.nstr(d2,4)} z3={mp.nstr(z3,4)} G_j={[mp.nstr(x,6) for x in g]}"
        if ex>0:
            de=mpf('0.01'); h=lambda z: 1-g[0]*exp(-z*(d1+d2+de))-g[1]*exp(-z*(d2+de))-g[2]*exp(-z*de)
            lo,hi=mpf(0),mpf(1000)
            for _ in range(900):
                m=(lo+hi)/2
                if h(m)<0: lo=m
                else: hi=m
            out+=f"  growth rate z={mp.nstr(lo,4)} h(0)={mp.nstr(h(0),3)}"
        print(out,flush=True)
