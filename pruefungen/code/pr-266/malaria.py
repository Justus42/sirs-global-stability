"""Rates of Djaoue et al. (arXiv 2603.15201, Table 1), typed in from the TeX source; own integration (scipy, no code of the author).
F(J) = (1/J) int beta_h-shape(a) i(a;J) da, cohort in absolute numbers with natural deaths mu and, optionally, disease deaths delta."""
import numpy as np
from scipy.integrate import solve_ivp
G0 = lambda a: 22.7*a*np.exp(-.0934*a); Gm = 22.7/.0934*np.exp(-1)
mu = lambda a: 5.8*(2e-3 + 9e-2*np.exp(-2.1*a) + 1e-4*np.exp(9e-2*a)); de = lambda a: 1e-3*(.658*np.exp(-.3405*a) + 4e-4*np.exp(4.44e-2*a))
r1 = lambda a: 6/(1 + 11*np.exp(-.05*a)); r2 = lambda a: 1/(5 - 4*np.exp(-.05*a)); b = lambda a: G0(a)/Gm; h = lambda a: G0(a)**.302
def sol(J, B=b, G=r1, W=r2, H=h, D=0., A=100.):
    """returns F and J dF/dJ (sensitivity equations: x=(s,i,r), y=J dx/dJ)"""
    def f(a, v):
        s, i, r, S, I, R, _, _ = v; l = J*B(a); g, w, m, d = G(a), W(a), mu(a), D*de(a)
        return [-l*s + w*r - m*s, l*s - (g + d + m)*i, g*i - (w + m)*r, -l*s - l*S + w*R - m*S, l*s + l*S - (g + d + m)*I, g*I - (w + m)*R, H(a)*i, H(a)*I]
    x = solve_ivp(f, (0, A), [1, 0, 0, 0, 0, 0, 0, 0], method='LSODA', rtol=1e-9, atol=1e-13).y[:, -1]
    return x[6]/J, (x[7] - x[6])/J
# control: R0 of the paper for Lambda_v = 5e6 is about 1.52 (0.83 for 1.5e6)
F0 = sol(1e-7)[0]; a = np.linspace(0, 300, 300001); L = np.exp(-np.cumsum(mu(a))*1e-3); life = np.trapezoid(L, a)
Lh, th, muv = 3.37e4, 219., 18.25; pop = Lh*life
F0d = sol(1e-7, D=1., A=150)[0]
for Lv in (5e6, 1.5e6):   # R0^2 = (Lv/muv^2) * int beta_h i / (Iv) with i linear in beta_v Iv
    print(f'control R0 (paper: 1.52 / 0.83), Lambda_v={Lv:g}: {np.sqrt(Lv/muv**2*Lh*(th*7.1e-2/pop)*(th*.022/pop)*F0d):.3f}')
print('ranges: r1 %.2f-%.2f (duration %.2f-%.2f y), r2 %.2f-%.2f; ages 0-80' % (r1(0), r1(80), 1/r1(80), 1/r1(0), r2(80), r2(0)))
Js = np.geomspace(1e-3, 300, 40)
def rep(name, **k):
    f0 = sol(1e-7, **k)[0]; v = np.array([sol(J, **k) for J in Js]); e = v[:, 1]/v[:, 0]; R = e/(1 - v[:, 0]/f0)
    print(f'{name:52s} rising: {bool((e > 0).any())}; largest R for J >= 0.01: {R[Js >= .01].max():.3f}', flush=True); return f0, v
f0, v = rep('Table 1, no disease deaths'); rep('Table 1, with disease deaths delta', D=1.)
from scipy.optimize import brentq
print('level at R0 = 5 (direct transmission): J =', round(brentq(lambda J: 5*sol(J)[0]/f0 - 1, .01, 50), 4))
A = np.linspace(.01, 80, 4000); wt = np.exp(-np.cumsum(mu(A))*(A[1] - A[0]))
def powr(x, k): m = np.exp(np.average(np.log(x(A)), weights=wt)); return lambda a: m*(np.maximum(x(a), 1e-9)/m)**k
for k in (2, 3, 5): rep(f'all rates: log-differences times {k}', B=powr(b, k), G=powr(r1, k), W=powr(r2, k), H=powr(h, k))
def smooth(d):   # Bretscher 2015, Table 4 (days); steps smoothed over 0.1 year for the integrator
    e = [5, 10, 20, 40, 60]; return lambda a: 365/(d[0] + sum((d[j+1] - d[j])/(1 + np.exp(-np.clip((a - e[j])/.05, -60, 60))) for j in range(5)))
for n, d in dict(Weibull=[124.2, 178.8, 80.2, 70.2, 75.3, 87.7], gamma=[54.6, 77.4, 43.1, 36.8, 40.6, 59.7], lognormal=[241.9, 285.5, 161.7, 158.4, 194.6, 220.4], exponential=[224.1, 317.9, 175.6, 128.8, 126.3, 131.4]).items():
    rep(f'Bretscher {n}, protection as in Table 1', G=smooth(d))
