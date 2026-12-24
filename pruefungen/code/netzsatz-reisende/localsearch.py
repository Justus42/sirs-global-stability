"""Search for an unstable equilibrium with outside force: random and by ascent on Re(lambda)/|lambda|. Control: the same
search on the movement model must find instability (movement.py). Usage: localsearch.py SEED"""
import numpy as np, sys, time
from scipy.optimize import minimize
from common import Net
rng=np.random.default_rng(int(sys.argv[1])); n=int(sys.argv[2])
def net(v):
    e=np.exp(np.clip(v,-9,9)); r=e[:6*n].reshape(6,n); W=e[6*n:6*n+2*n*n].reshape(2,n,n); return Net(*r,W[0],W[1],p=np.zeros(n),h=e[6*n+2*n*n:])
def val(v):
    N=net(v); u=N.eq(it=3000); l=N.spec(u); return max(l.real/abs(l))
D=7*n+2*n*n; best=-9; t0=time.time(); k=0
while time.time()-t0<40:
    c=[rng.normal(0,2.5,D) for _ in range(30)]; f=[val(v) for v in c]; v=c[int(np.argmax(f))]; k+=30
    m=minimize(lambda v:-val(v),v,method='Nelder-Mead',options=dict(maxfev=600,adaptive=True)); k+=600; best=max(best,-m.fun)
print(f"{n} cities, {k} networks, largest Re/|lambda| = {best:.2e}")
