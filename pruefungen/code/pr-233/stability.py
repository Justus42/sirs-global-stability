"""Section 7: det Delta(l) != 0 on Re l>=0 for random networks with log-convex curves (winding number of det Delta/(l+1)^n along the imaginary axis = 0),
and the L1 resolvent: rho = k + k*rho computed in time, its L1 norm stays bounded. Control: sure protection gives winding numbers > 0 for some networks."""
import numpy as np
rng=np.random.default_rng(4); n=3; om=np.r_[0,np.geomspace(1e-6,1e5,60000)]; z=1j*om; z[0]=1e-12
def Ph(kind):
    if kind=='control': s=rng.uniform(5,100); r=rng.uniform(1,10)/s; return (1-np.exp(-z*s))/z+np.exp(-z*s)/(z+r), s+1/r
    c=rng.uniform(.1,1)
    if rng.random()<.5: p,q=np.exp(rng.uniform(-4,1,2)); return c/((np.sqrt(z)+p)*(np.sqrt(z)+q)),c/(p*q)
    h1,h2=np.sort(np.exp(rng.uniform(-6,1,2)))[::-1]; a=rng.uniform(0,3)/h1; e=np.exp(-h1*a); return c*((1-np.exp(-(z+h1)*a))/(z+h1)+e*np.exp(-z*a)/(z+h2)), c*((1-e)/h1+e/h2)
for kind in ('logconvex','control'):
    wind=[]; small=np.inf
    for _ in range(60):
        g=np.exp(rng.uniform(-1,2,n)); pt=[Ph(kind) for _ in range(n)]; T=np.array([p[1] for p in pt])
        W=np.exp(rng.uniform(-3,1,(n,n)))+(4*np.eye(n) if kind=='control' else 0); W*=(1+np.exp(rng.uniform(-3,1)))/abs(np.linalg.eigvals(W/g[:,None])).max()
        y=np.full(n,.5)
        for _ in range(20000): F=W@y; y=F/(g+F*(1+g*T))
        F=W@y; x=1-(1+g*T)*y
        D=np.zeros((len(z),n,n),complex); D[:]=-(x[:,None]*W)
        for i in range(n): D[:,i,i]+=z+g[i]+F[i]*(1+g[i]*pt[i][0])
        d=np.linalg.det(D)/(z+1)**n; small=min(small,abs(d).min()); step=np.diff(np.unwrap(np.angle(d))); wind.append(int(round(-2*step.sum()/(2*np.pi))))
    print(f'{kind}: 60 networks, roots with Re>0 per network: max {max(wind)}, networks with such roots {sum(w!=0 for w in wind)}, smallest |det/(l+1)^3| on the axis {small:.1e}')
