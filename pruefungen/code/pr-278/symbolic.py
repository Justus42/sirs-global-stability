# own symbolic checks: (3)+(4)+(5) -> (6), (10), (11), (12)
import sympy as sp
s,q,i,e,l,m,w,g=sp.symbols('s q i e l m w g',positive=True); Pi,dP,h=sp.symbols('Pi dPi h',real=True)
G=lambda x:x-1-sp.log(x)
def D(F,k): 
    ds=-m*l*s+w*(1-s)-k*w*i; dq=-l*q+w*(1-q)-k*w*e; di=m*l*s-g*i; de=l*q-g*e
    return sum(sp.diff(F,v)*d for v,d in ((s,ds),(q,dq),(i,di),(e,de)))
F=q*G(s/q)+e*G(i/e); u=s/q;n=i/e
z=lambda x: sp.simplify(sp.expand(sp.expand_log(sp.expand(x),force=True)))
tot=Pi*D(F,0)+(g*Pi-h)*e*G(n)+dP*q*G(u)
# integrand identity: tot + h e G(n) - Pi l q G(m) = -(w Pi - dP) q G(u) - w Pi G(1/u) - Pi l q G(mu/n)
print('(6)',z(tot+h*e*G(n)-Pi*l*q*G(m)+(w*Pi-dP)*q*G(u)+w*Pi*G(1/u)+Pi*l*q*G(m*u/n)))
print('SIRS remark',z(D(q*G(u),1)-D(q*G(u),0)-(w*e*G(1/u)-w*(1-1/u)*(i-e))))
a=sp.symbols('a');b,S,W,H=[sp.Function(x)(a) for x in 'bSWH'];J=sp.symbols('J');lam=J*b
Sp=-lam*S+W*(1-S)
print('(10)',sp.simplify(sp.diff(b,a)*S+b*Sp+(lam+W)*b*S-(sp.diff(b,a)*S+W*b)))
hs=(sp.diff(H,a)/S-H*Sp/S**2); print('(11)',sp.simplify((lam+W)*H/S-hs/2-(H/S)*(lam/2+W/2+W/(2*S))+sp.diff(H,a)/S/2))
print('(12)',sp.simplify(H*W*b**2-b**2*(sp.diff(H,a)*S+H*Sp)/2-b**2/2*(H*(lam*S+W+W*S)-sp.diff(H,a)*S)))
