# Random probe (floating point, a hint only): inequality (*) of the mixture theorem when the protection
# time D has a log-convex density that is NOT a mixture of exponentials (piecewise exponential).
import numpy as np
rng=np.random.default_rng(1)
# period L, grid n ; folded kernels; infectious exp mean 1, D density log-convex but not CM
n=1024
def fold(f,L,K=4000):
    h=L/n; t=(np.arange(n*max(1,int(80/L)+1))+.5)*h; v=f(t); return v.reshape(-1,n).sum(0)*h
count=0; worst=9; w2=9;w3=9
for it in range(3000):
    L=10**rng.uniform(-.3,1.7); a=10**rng.uniform(-1,1.3); b=a*10**rng.uniform(-2,0); c=10**rng.uniform(-1.5,.7)
    b=max(b,.15)
    if b>=a: continue
    g=lambda t: np.where(t<c,np.exp(-a*t),np.exp(-a*c-b*(t-c)))
    fd=fold(g,L); m=fd.sum(); fd/=m
    e=fold(lambda t:np.exp(-t),L); e/=e.sum()
    tt=(np.arange(200000)+.5)*(80/200000); th=(tt*g(tt)).sum()/g(tt).sum()
    Fe=np.fft.fft(e); Fd=np.fft.fft(fd)
    J=np.zeros(n); x=np.arange(n)/n
    for k in range(1,rng.integers(2,6)): J+=rng.normal()*np.cos(2*np.pi*(k*x+rng.random()))*rng.uniform(.3,3)
    J=np.exp(J)
    y=np.fft.ifft(Fe*np.fft.fft(J)).real; r=np.fft.ifft(Fd*np.fft.fft(y)).real
    dr=y-r; w=2*np.pi*np.fft.fftfreq(n,L/n); D=np.fft.fft(dr); w[0]=1; Z=np.fft.ifft(np.where(np.arange(n)==0,0,D/(1j*w))).real; Z+=th*y.mean()-Z.mean()
    s=rng.uniform(.3,.999)/(y+Z).max(); J,y,r,Z=J*s,y*s,r*s,Z*s
    S=1-y-Z
    if Z.min()<0: continue
    count+=1
    worst=min(worst,(J/S).mean()*np.exp(np.log(S).mean())/J.mean()); w2=min(w2,1-(y/r).mean()); B=1-Z; w3=min(w3,th*(y/B).mean()/(Z/B).mean())
print("samples",count,"(*) min Quotient",worst,"(2) min 1-<y/r>",w2,"(3) min Quotient",w3)
