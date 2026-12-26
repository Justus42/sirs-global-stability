# identities of the key lemma, own symbolic check
from sympy import *
l,sg,g,w,s,i,r,j,rho=symbols('lambda sigma g w s i r j rho')
i=1-s-r; p=j+rho; D=i-j; P=-p
ds=-l*s+w*r; di=l*s-g*i; dr=g*i-w*r; dj=l*(sg*s-p)-g*j; drho=g*j-w*rho; dp=dj+drho; dD=di-dj
print("s+i+r const",simplify(ds+di+dr)); print("(2)",simplify(dD-(l*(s*(1-sg)+p)-g*D)))
y=P/s; print("(4)",simplify(ds/s+(-dp*s-P*ds)/s**2-(-l*(1+sg)+w/s*(r+rho-y*r))))
print("rP+2is-P^2",simplify(r*P+2*i*s-P**2-s*(r*(y-2)+2-s*(2+y**2))))
W=2*s*D-p**2; dW=2*ds*D+2*s*dD-2*p*dp; k=-l-g+w*(r+p)/s
print("(6)",simplify(dW-(k*W+l*(p**2+2*s*(1-sg)*(s+p))+(2*w-g)*p**2+w*P/s*(r*P+2*i*s-P**2))))
