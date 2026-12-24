# Shift for infected newcomers plus outside pressure, two cities, exact. Also the control without the outside pressure h0.
import sympy as sp
n=2; S=lambda s:sp.symbols(s+'0:2',positive=True)
mu,p,ea,ey,al,r0,ry,e0,ka,ga,nu,de,h,X,A,Y,Z=map(S,['mu','p','ea','ey','al','r','ry','e','ka','ga','nu','de','h','X','A','Y','Z'])
WA=sp.Matrix(2,2,sp.symbols('a00 a01 a10 a11')); WI=sp.Matrix(2,2,sp.symbols('i00 i01 i10 i11'))
am=[mu[i]*ea[i]/r0[i] for i in range(n)]; ym=[(mu[i]*ey[i]+al[i]*am[i])/ry[i] for i in range(n)]
zm=[(mu[i]*p[i]+ka[i]*am[i]+ga[i]*ym[i])/e0[i] for i in range(n)]
h0=[h[i]+sum(WA[i,j]*am[j]+WI[i,j]*ym[j] for j in range(n)) for i in range(n)]
def orig(x,a,y,z):
    J=[x[i]*(h[i]+sum(WA[i,j]*a[j]+WI[i,j]*y[j] for j in range(n))) for i in range(n)]
    return [[mu[i]*(1-p[i]-ea[i]-ey[i])-(mu[i]+nu[i])*x[i]+de[i]*z[i]-J[i], mu[i]*ea[i]+J[i]-r0[i]*a[i],
             mu[i]*ey[i]+al[i]*a[i]-ry[i]*y[i], mu[i]*p[i]+ka[i]*a[i]+ga[i]*y[i]+nu[i]*x[i]-e0[i]*z[i]] for i in range(n)]
def shifted(H):
    J=[X[i]*(H[i]+sum(WA[i,j]*A[j]+WI[i,j]*Y[j] for j in range(n))) for i in range(n)]
    return [[mu[i]*(1-p[i]-ea[i]-ey[i])+de[i]*zm[i]-(mu[i]+nu[i])*X[i]+de[i]*Z[i]-J[i], J[i]-r0[i]*A[i],
             al[i]*A[i]-ry[i]*Y[i], ka[i]*A[i]+ga[i]*Y[i]+nu[i]*X[i]-e0[i]*Z[i]] for i in range(n)]
add=lambda u,m:[u[i]+m[i] for i in range(n)]
L=orig(X,add(A,am),add(Y,ym),add(Z,zm))
ok=lambda H:all(sp.simplify(L[i][k]-shifted(H)[i][k])==0 for i in range(n) for k in range(4))
print('shift with h0 exact:',ok(h0)); print('control, h instead of h0 (must be False):',ok(h))
