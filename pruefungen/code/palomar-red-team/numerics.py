# Independent numerical attack on the statements of lean/Challenge.lean (written without looking at repo code).
# Usage: python3 numerics.py   (numpy, scipy, sympy; about one minute)
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(93)
def irr(n):
    W=rng.lognormal(0,1.5,(n,n))*(rng.random((n,n))<.4)
    p=rng.permutation(n)
    for a in range(n): W[p[a],p[(a+1)%n]]+=rng.lognormal(0,1)
    return W
res=dict(run=0,conv_fail=0,ext_fail=0)
curves=[lambda y:y, lambda y:y/(1+y), lambda y:np.minimum(y,1), lambda y:1-np.exp(-y)]
def main_model(n,above):
    g_=rng.lognormal(0,1,n); d=rng.lognormal(-1,1.2,n)
    nu=np.where(rng.random(n)<.3,0,rng.lognormal(0,1.2,n))
    mS=np.where(rng.random(n)<.25,0,rng.lognormal(-1.5,1,n)); op=mS>0
    mI=np.where(op,mS+rng.exponential(1,n)*(rng.random(n)<.8),0)
    mR=np.where(op,mS+rng.exponential(1,n)*(rng.random(n)<.8),0)
    f=nu>g_; mR=np.where(op&f,np.minimum(mR,mI),mR)
    x0=np.where(op,mS*(d+mR)/np.where(op,mS*(d+mR)+nu*mR,1),d/(d+nu))
    W=irr(n); C=rng.integers(0,4,(n,n))
    r0=max(abs(np.linalg.eigvals(x0[:,None]*W/(g_+mI)[None,:])))
    R=rng.uniform(1.05,6) if above else rng.uniform(.3,.97); W*=R/r0
    def F(y): 
        out=np.zeros(n)
        for k,c in enumerate(curves): out+=(W*(C==k))@c(y)
        return out
    def rhs(t,s):
        x,y,z=s[:n],s[n:2*n],s[2*n:]; J=x*F(y)
        return np.concatenate([mS*(1-x)-nu*x+d*z-J, J-(g_+mI)*y, g_*y+nu*x-(d+mR)*z])
    ends=[]; rate=min(d.min(),g_.min(),*(mS[op] if op.any() else [9])); T=400/rate
    for _ in range(3):
        a=rng.dirichlet([.4]*3,n); a[:,1]*=rng.random(n)<.7
        if not a[:,1].any(): a[0,1]=1e-6
        size=np.where(op,rng.uniform(.1,5,n),1); a=a/a.sum(1,keepdims=True)*size[:,None]
        s=solve_ivp(rhs,(0,T),a.T.ravel(),method='LSODA',rtol=1e-9,atol=1e-13)
        ends.append(s.y[:,-1])
    ends=np.array(ends); res['run']+=1; z0=nu*x0/(d+mR); free=np.concatenate([x0,0*x0,z0])
    if above:
        if np.abs(ends-ends[0]).max()>1e-4 or ends[0][n:2*n].min()<=1e-12: res['conv_fail']+=1; print('above',n,R,np.abs(ends-ends[0]).max(),ends[0][n:2*n])
    elif np.abs(ends-free).max()>1e-3: res['ext_fail']+=1; print('below',n,R,np.abs(ends-free).max())
k=0
while k<331:
    main_model(int(rng.integers(1,5)),k%2==0); k+=1
print('main model:',res)
# formula for V' in EXPLAINER.md (basic model), checked against the direct derivative
m=0
for _ in range(300):
    n=int(rng.integers(1,5)); W=irr(n); y=rng.uniform(.02,.45,n); z=rng.uniform(.02,.45,n); x=1-y-z
    ga=x*(W@y)/y; de=ga*y/z   # equilibrium prescribed
    B=x[:,None]*W*y[None,:]; 
    A=np.diag(B.sum(1))-B.T; u,sv,vt=np.linalg.svd(A); c=np.abs(vt[-1])
    be=c[:,None]*B; assert np.allclose(be.sum(0),be.sum(1))
    X=rng.dirichlet([.6]*3,n)+1e-9; X/=X.sum(1,keepdims=True); a,b,e=X.T
    dx=de*e-a*(W@b); dy=a*(W@b)-ga*b; dz=ga*b-de*e
    V1=(c*((1-x/a)*dx+(1-y/b)*dy+y*(1-z/e)*dz)).sum()
    h=lambda r:r-1-np.log(r); s,v,q=a/x,b/y,e/z
    V2=-(be*h(s[:,None]*v[None,:]/v[:,None])).sum()-(c*de*z*((1-a)*(h(q/s)+h(1/q))+a*h(1/s))).sum()
    m=max(m,abs(V1-V2)/(1+abs(V1)))
print('formula for V-prime, max rel. error',m)
# three stages of immunity: equilibrium and eigenvalues of the example
import sympy as sp
Y,a1,b1,c1,L=sp.symbols('y a b c L'); be_,g=152,133
f=sp.Matrix([be_*(1-Y-a1-b1-c1)*Y-g*Y,g*Y-a1,a1-b1,b1-c1])
sol=sp.solve(list(f),[Y,a1,b1,c1],dict=True); print(sol, sp.Rational(152,133))
e=[s for s in sol if s[Y]!=0][0]; J=f.jacobian([Y,a1,b1,c1]).subs(e); print([complex(r) for r in np.linalg.eigvals(np.array(J,dtype=float))])
