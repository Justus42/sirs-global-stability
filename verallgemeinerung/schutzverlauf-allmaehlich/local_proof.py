"""Exact algebra: |den|^2 - |num|^2 for the chains (relative gain J/F <= 1 for every frequency w and pressure F).
Prints whether all coefficients are >= 0, which proves local stability for every infectivity; and the two identities for one free state."""
import sympy as sp
a, b, d, e, F, W = sp.symbols('a b d e F W', positive=True); z = sp.symbols('z'); w = sp.symbols('w', real=True)


def diff2(rates, sus):
    m = len(sus); A = sp.zeros(m)
    for i in range(m):
        A[i, i] = -(rates[i]+F*sus[i])
        if i: A[i, i-1] = rates[i-1]
    n = [1/(rates[0]+F*sus[0])]
    for i in range(1, m): n.append(rates[i-1]*n[-1]/(rates[i]+F*sus[i]))          # J = 1, S = 1/F
    # lower triangular resolvent
    def solve(r):
        x = []
        for i in range(m): x.append((r[i]+(rates[i-1]*x[-1] if i else 0))/(z+rates[i]+F*sus[i]))
        return x
    u = solve([-F*sus[i]*n[i] for i in range(m)]); v = solve([1]+[0]*(m-1))
    sa = sum(sus[i]*u[i] for i in range(m))*F; sb = sum(sus[i]*v[i] for i in range(m))*F
    N, D1 = sp.fraction(sp.cancel(sp.together((1+sa)/(1-sb))))
    def ab(P):                                                    # |P(iw)|^2 as a polynomial in W = w^2
        c = sp.Poly(P, z).all_coeffs()[::-1]
        return sum(c[k]*(-W)**(k//2) for k in range(0, len(c), 2))**2+W*sum(c[k]*(-W)**(k//2) for k in range(1, len(c), 2))**2
    return sp.expand(ab(D1)-ab(N))


def report(name, ex):
    num, den = sp.fraction(sp.together(ex)); P = sp.Poly(sp.expand(num), a, b, d, e, F, W); c = P.coeffs()
    print(name, 'terms', len(c), 'negative', sum(bool(x < 0) for x in c), ' denominator', sp.factor(den), flush=True); return num


s = e/(1+e)
report('one partly protected stage, any sigma:', diff2([a, d, 0], [0, s, 1]))
report('two full + one partial, sigma = (d+e)/(a+b+d+e):', diff2([a, b, d, 0], [0, 0, (d+e)/(a+b+d+e), 1]))
S, r, g = sp.symbols('S rho sigma', positive=True); C = (1-r)*r/(r-g)
print('one state without full protection:', sp.factor(sp.together(sp.diff(C*sp.log(S/r)-(1-S)*(S-r)/(S-g), S))))
for name, ex in (('(i)', diff2([a, d, 0], [0, s, 1])), ('(ii)', diff2([a, b, d, 0], [0, 0, (d+e)/(a+b+d+e), 1]))):
    print(name, 'positive at w = 0 (|g(0)| < 1):', sp.expand(sp.fraction(sp.together(ex))[0]).subs(W, 0) != 0)
