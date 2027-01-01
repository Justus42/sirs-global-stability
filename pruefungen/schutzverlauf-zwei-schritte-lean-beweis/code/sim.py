# Hint only: explicit Euler, infectivity with latency and a peak, cut off by full protection.
import numpy as np
rng=np.random.default_rng(7)
def run(c,d,s,R,lat,w,T,dt,z,p):
    n=int(T/dt); a=np.arange(int((lat+w)/dt)+1)*dt
    lam=np.where(a>=lat,np.exp(-c*a),0.); lam*=R/(lam.sum()*dt)
    L=len(lam); lr=lam[::-1]; j=np.zeros(n+L); S=0
    j[:L]=c*z
    for i in range(n):
        F=dt*(lr@j[i:i+L]); S=1-p-z+s*p; q=S*F; j[i+L]=q
        z,p=z+dt*(q-c*z),p+dt*(c*z-d*p-s*F*p)
    return p,z,F,S
worst=0
for k in range(12):
    c=1.;d=np.exp(rng.uniform(-3,2));s=rng.uniform(.02,.98);R=rng.uniform(1.3,12);lat=rng.uniform(0,2);w=rng.uniform(.1,1)
    b=d+c*(1-s)-c*s*(R-1);F=(-b+np.sqrt(b*b+4*s*c*d*(R-1)))/(2*s); zE=F/(c*R);pE=F/(R*(d+s*F))
    p,z,Fn,S=run(c,d,s,R,lat,w,250,.01,rng.uniform(.01,.5),rng.uniform(0,.5))
    e=max(abs(p-pE),abs(z-zE),abs(Fn-F)/F); worst=max(worst,e)
    print(f'd={d:.2f} sigma={s:.2f} R0={R:.1f} latency={lat:.2f} error={e:.1e}')
print('worst',worst)
