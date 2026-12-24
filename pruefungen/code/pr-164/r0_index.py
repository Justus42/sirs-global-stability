"""R0 index check: F V^-1 for two cities carries mu_j (infecting city), not mu_i; needs sympy."""
import sympy as sp
n=2
S=sp.symbols('S0:2',positive=True);mu=sp.symbols('m0:2',positive=True)
al=sp.symbols('a0:2',positive=True);dA=sp.symbols('p0:2',positive=True);dI=sp.symbols('q0:2',positive=True)
bA=sp.Matrix(2,2,sp.symbols('x0:4'));bI=sp.Matrix(2,2,sp.symbols('y0:4'))
X=sp.diag(*S);Z=sp.zeros(2)
F=sp.Matrix(sp.BlockMatrix([[X*bA,X*bI],[Z,Z]]))
V=sp.Matrix(sp.BlockMatrix([[sp.diag(*[al[i]+dA[i]+mu[i] for i in range(2)]),Z],[-sp.diag(*al),sp.diag(*[dI[i]+mu[i] for i in range(2)])]]))
K=(F*V.inv())[:2,:2]
f=lambda k: sp.Matrix(2,2,lambda i,j:(lambda c:S[i]*(bA[i,j]/(al[j]+dA[j]+mu[c])+bI[i,j]*al[j]/((al[j]+dA[j]+mu[c])*(dI[j]+mu[c]))))(j if k=='j' else i))
print('F V^-1 mit mu_j:',sp.simplify(K-f('j'))==sp.zeros(2)); print('mit mu_i:',sp.simplify(K-f('i'))==sp.zeros(2))
N=sp.symbols('N0:2',positive=True);D=sp.diag(*N)
print('Personen: charpoly gleich', sp.simplify((D*K*D.inv()).trace()-K.trace())==0, sp.simplify((D*K*D.inv()).det()-K.det())==0)
