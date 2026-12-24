"""Representation 1/P^ = a + x + int (1-e^(-ux)) mu(du), mu >= 0, checked in its discrete form (Kaluza): with a_n = P(nh), all c_n >= 0,
where a_n = sum_{k=1..n} c_k a_{n-k}. Also the kernel r of gamma P^/(1+gamma P^). Exact-sign test up to rounding.
Control: curves whose hazard of loss rises somewhere must give a negative c_n."""
import numpy as np
rng=np.random.default_rng(1); N=3000
def curve(kind):
    J=int(rng.integers(2,7)); hz=np.exp(rng.uniform(-6,1.5,J)); br=np.r_[0,np.sort(np.exp(rng.uniform(-3,3.5,J-1)))]
    if kind=='falling': hz=np.sort(hz)[::-1]
    if kind=='sure protection first': hz=np.r_[0,np.sort(hz[1:])[::-1]]
    if kind=='rising once': hz=np.sort(hz)[::-1]; j=rng.integers(1,J); hz[j]=hz[j-1]*1.2
    t=np.arange(N)*h
    if kind=='stretched': return np.exp(-np.exp(rng.uniform(-1,1))*t**rng.uniform(.2,.95))
    H=np.zeros(N)
    for j in range(J): H+=hz[j]*np.clip(t-br[j],0,(br[j+1]-br[j]) if j<J-1 else np.inf)
    return np.exp(-H)
for kind in ('falling','stretched','rising once','sure protection first'):
    worst=np.inf; neg=0; rneg=np.inf; cnt=400; s_max=0
    for _ in range(cnt):
        h=np.exp(rng.uniform(-4,-1)); a=curve(kind); g=np.exp(rng.uniform(-2,6))
        # power-series inverse by recursion
        inv=np.zeros(N); inv[0]=1
        for n in range(1,N): inv[n]=-a[1:n+1]@inv[n-1::-1]
        c=-inv[1:]; worst=min(worst,c.min()); neg+=c.min()<-1e-13; s_max=max(s_max,c.sum())
        q=g*h; A=q*a; A[0]+=1; r=np.zeros(N)          # r = A'/(1+A') with A' = q a
        for n in range(N): r[n]=(q*a[n]-(A[1:n+1]@r[n-1::-1] if n>0 else 0))/A[0]
        rneg=min(rneg,r.min())
    print(f'{kind}: {cnt} curves, curves with a negative c_n: {neg}, smallest c_n {worst:.2e}, largest sum c_n {s_max:.6f}, smallest r_n {rneg:.2e}',flush=True)
