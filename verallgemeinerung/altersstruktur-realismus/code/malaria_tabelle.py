"""Published malaria-type rates: Djaoue, Richard, Perasso, Damakoa (arXiv 2603.15201), Table 1.
Is Phi strictly decreasing, how far from rising, and what if the age profiles are exaggerated?"""
import numpy as np
from kohorte import curve, cohort

n = 1600; A = 80.; da = np.full(n, A/n); a = (np.arange(n)+.5)*A/n
g0 = 6/(1+11*np.exp(-.05*a)); w0 = 1/(5-4*np.exp(-.05*a))
G0 = 22.7*a*np.exp(-.0934*a); b0 = G0/G0.max(); h0 = G0**.302
mu = 5.8*(2e-3+9e-2*np.exp(-2.1*a)+1e-4*np.exp(.09*a))
delta = 1e-3*(.658*np.exp(-3.405e-1*a)+4e-4*np.exp(4.44e-1*np.minimum(a, 60)))
l = np.exp(-np.cumsum(mu*da))
Js = np.geomspace(1e-3, 300, 45)          # maximal force of infection per year

def report(name, b, g, w, h):
    c = curve(Js, da, b, g, w, h, l); el = c[:, 1]/c[:, 0]
    r = el/np.maximum(1-c[:, 0]/curve([1e-8], da, b, g, w, h, l)[0, 0], 1e-12)
    print(f'{name:44s} max R (J>=0.01) {r[Js >= .01].max():8.3f}   rising somewhere: {bool((el > 0).any())}')

if __name__ == '__main__':
    print('ranges: g %.2f-%.2f, w %.2f-%.2f, h ratio (age 1-80) %.1f' % (g0.min(), g0.max(), w0.min(), w0.max(), h0[a > 1].max()/h0[a > 1].min()))
    # disease deaths delta are omitted (at most a few 1e-3 per year below age 50)
    report('Table 1', b0, g0, w0, h0)
    report('constant b and h', 0*a+1, g0, w0, 0*a+1)
    for k in (2, 3, 5):
        gm = lambda x: np.exp(np.average(np.log(np.maximum(x, 1e-9)), weights=l))
        ex = lambda x: gm(x)*(np.maximum(x, 1e-9)/gm(x))**k
        report(f'all log-differences times {k}', *(ex(x) for x in (b0, g0, w0, h0)))
    # Bretscher et al. 2015 durations (days, Weibull and exponential fits) by age group
    def steps(v, e): return np.array(v)[np.searchsorted(e, a, side='right')]
    e = [5, 10, 20, 40, 60]
    for nm, d in (('Weibull', [124.2, 178.8, 80.2, 70.2, 75.3, 87.7]), ('exponential', [224.1, 317.9, 175.6, 128.8, 126.3, 131.4])):
        for wn, w in (('w Table 1', w0), ('w=1/5', 0*a+.2), ('w=2', 0*a+2.)):
            report(f'Bretscher {nm}, {wn}', b0, 365/steps(d, e), w, h0)
