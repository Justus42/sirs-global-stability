"""Local threshold for other protection distributions with the same mean T (generation time exponential, mean 1). Hint, not a proof."""
import numpy as np
w=np.exp(np.linspace(np.log(1e-3),np.log(3),5000)); z=1j*w
def unstable(f,T,R0):
    g=np.unwrap(np.angle(1+(R0-1)/T*(1-f)/z-1/(1+z))); return abs(g[-1]-g[0])>3
u=np.linspace(-6,6,601); p=np.exp(-u*u/2); p/=p.sum()
def logn(c,y): s=np.sqrt(np.log(1+c*c)); return np.exp(-1j*np.outer(y,np.exp(s*u-s*s/2)))@p
S={'gamma':lambda c,y:np.exp(-np.log1p(1j*y*c*c)/c**2),'lognormal':logn,'uniform':lambda c,y:np.exp(-1j*y)*np.sinc(y*c*3**.5/np.pi),
   'two fixed durations, half each':lambda c,y:np.exp(-1j*y)*np.cos(y*c)}
for T,R0 in ((50,3),(100,2)):
    for n,f in S.items():
        print(f'T/mu={T} R0={R0} {n}: unstable at cv',*[f'{100*c:.0f}' for c in np.arange(.05,.57,.01) if unstable(f(c,w*T),T,R0)])
