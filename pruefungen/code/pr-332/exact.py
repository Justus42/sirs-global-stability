"""Prueferprogramm zu PR 332: Beispiel 7, Satz 3, Satz 5 (Rueckrichtung), Gitterfall in Satz 4. Eigene Herleitung, nichts aus dem PR uebernommen."""
from flint import arb, acb, fmpq_poly, fmpq, ctx
import mpmath as mp
ctx.dps = 40; mp.mp.dps = 30
print('A. Beispiel 7: Zustand (V1,V2,V3,F), V-Kette mit Rate 1, S=1-V1-V2-V3, F\'=rho*(R0*S*F-F)')
# Jacobi-Matrix im Gleichgewicht: J=SF, S*=1/R0, F*=1/30, J*=F*/R0
import sympy as sp
R0, rho, Fs = sp.Rational(11, 10), 300, sp.Rational(1, 30)
V1, V2, V3, F, s = sp.symbols('V1 V2 V3 F s')
S = 1-V1-V2-V3; f = [S*F-V1, V1-V2, V2-V3, rho*(R0*S*F-F)]
eq = {V1: Fs/R0, V2: Fs/R0, V3: Fs/R0, F: Fs}
print('  Rest im Gleichgewicht', [sp.simplify(x.subs(eq)) for x in f])
cp = sp.Matrix(f).jacobian([V1, V2, V3, F]).subs(eq).charpoly(s).as_expr()
print('  charakteristisches Polynom', cp)
p = fmpq_poly([fmpq(int(c.p), int(c.q)) for c in reversed(sp.Poly(cp, s).all_coeffs())])
for r, m in p.complex_roots(): print('  Wurzel (Intervall)', r.str(12), 'Re>0 sicher:', bool(r.real > 0))
print('B. Satz 5, Rueckrichtung: c = w*|Im P|/|Re P| und R0 bei Annaeherung an den Vorzeichenwechsel von Re P^ (zeigt: beliebig grosse c genuegen)')
for k in (mp.mpf('2.2'), mp.mpf(3), mp.mpf(5)):
    P = lambda z: (1-(1+z)**(-k))/z
    w0 = mp.tan(mp.pi/k)       # Re P^(iw)=sin(k a)cos^k(a)/w, a=arctan w
    for q in ('1.3', '1.03', '1.003'):
        w = w0*mp.mpf(q); v = P(1j*w)
        c = w*abs(v.imag)/abs(v.real); F0 = abs(1j*w/(c+1j*w))/abs(v)
        # etwas groesseres F oder c: Wurzel rechts der Achse?
        best = max((mp.findroot(lambda z: 1+F1*P(z)-c1/(c1+z), mp.mpc(0, w)).real for F1 in (F0*mp.mpf('.98'), F0*mp.mpf('1.02')) for c1 in (c*mp.mpf('.98'), c*mp.mpf('1.02'))))
        print('  Form', mp.nstr(k, 3), 'w', mp.nstr(w, 6), 'c', mp.nstr(c, 6), 'R0', mp.nstr(1+k*F0, 6), 'Rest', mp.nstr(abs(1+F0*v-c/(c+1j*w)), 3), 'Re Wurzel daneben', mp.nstr(best, 4))
print('C. Gitterfall zu Satz 4: zeta in {0,1,2,..}: P nicht konstant, aber P^(2 pi i)=0')
for name, pk in (('zeta=1', {1: 1}), ('0:0.5, 1:0.3, 2:0.2', {0: mp.mpf('.5'), 1: mp.mpf('.3'), 2: mp.mpf('.2')}), ('geometrisch auf 0,1,2,..', {j: mp.mpf('.5')**(j+1) for j in range(80)})):
    Ph = lambda w: sum(p*(1-mp.e**(-1j*w*j)) for j, p in pk.items())/(1j*w)
    print('  ', name, '|P^(2 pi i)| =', mp.nstr(abs(Ph(2*mp.pi)), 3), ' kleinstes Re P^ =', mp.nstr(min(mp.re(Ph(mp.mpf(i)/50)) for i in range(1, 1000)), 5))
