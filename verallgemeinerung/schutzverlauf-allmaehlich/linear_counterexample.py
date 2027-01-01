"""Safe phase Exp(c), then everybody loses protection linearly over time 1 (concave). Mean protection curve w.
Re what(iw) = c [c(1-cos w) + w sin w] / (w^2 (c^2+w^2)), negative just below w = 2 pi for every c. Checks this formula, and the
full condition |G| >= F|K| at small F with adaptive quadrature (mpmath)."""
import mpmath as mp
mp.mp.dps = 25


def what(c, w): z = 1j*w; L = 1/z-(1-mp.exp(-z))/z**2; return (1+c*L)/(c+z)


def margin(c, F, w):
    z = mp.mpc(0, w); g = lambda v: mp.exp(-F*(v*v/2 if v < 1 else v-mp.mpf(1)/2))
    tail1 = mp.exp(-F/2)*mp.exp(-z)/(F+z)                     # int_1^inf e^{-zv} g
    gh = mp.quad(lambda v: mp.exp(-z*v)*g(v), [0, .5, 1])+tail1
    up = lambda a: mp.quad(lambda v: mp.exp(-z*v)*g(v), [a, 1])+tail1
    K = mp.quad(lambda a: a*mp.exp(z*a)*up(a), [0, .5, 1])+mp.exp(-F/2)/(F+z)/F
    G = (1+c*gh)/(c+z); return abs(G)/abs(F*K)-1


for c in (mp.mpf(1)/5, 1, 5, 30):
    w = min((4+mp.mpf(j)*2*(mp.pi-2)/200 for j in range(200)), key=lambda t: what(c, t).real)
    f = c*(c*(1-mp.cos(w))+w*mp.sin(w))/(w**2*(c**2+w**2))
    print('c', mp.nstr(c, 4), ' w', mp.nstr(w, 6), ' Re what', mp.nstr(what(c, w).real, 8), ' formula', mp.nstr(f, 8),
          ' |G|/|FK|-1 at F=.05,.3:', *[mp.nstr(margin(c, mp.mpf(F), w), 6) for F in ('0.05', '0.3')], flush=True)
