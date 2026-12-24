"""Two states of protection: strong (loss rate e, moves on with rate c) -> weak (loss rate d).  y' = x f - g y, z1' = g y - (c+e) z1, z2' = c z1 - d z2.
Part 1 (sympy): formulas of SATZ.md section 3.  Part 2: V' computed directly from the differential equations at random states of random networks with e <= d.
Usage: two_states.py [seed]"""
import sys, numpy as np, sympy as sp
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0

def symbolic():
    s, v, u1, u, ph = sp.symbols('s v u1 u phi', positive=True); g, c, d, F = sp.symbols('g c d F', positive=True); r = sp.Symbol('r', nonnegative=True)
    e = r                                                   # leak from the strong state
    Z1r, Z2r = g/(c+e), g*c/((c+e)*d)                       # Z1/Y, Z2/Y
    Y = sp.Symbol('Y', positive=True); X = 1 - Y*(1+Z1r+Z2r); Z1, Z2 = Y*Z1r, Y*Z2r; M, N = Z1+Z2, Y+Z1+Z2
    ze, la, th = Z1/M, M/N, Y/N; om = e*(c+d)/(d*(c+e)); pi = e/(c+e)
    assert sp.simplify(pi - om*ze) == 0 and sp.simplify(1-om - c*(d-e)/(d*(c+e))) == 0
    x, y, z1, z2 = s*X, v*Y, u1*Z1, u*Z2; f = ph*g*Y/X      # f* = g Y / X
    dx, dy, dz1, dz2 = e*z1+d*z2-x*f, x*f-g*y, g*y-(c+e)*z1, c*z1-d*z2
    dV = la*(1-1/s)*dx + (1-1/v)*dy + (1-om)*Y*Z1/M*(1-1/u1)*dz1 + Z1*(d-e)/d*(1-1/u)*dz2
    cc = 1+(s-1)*(1-th*v); rho = ph/v
    F2 = -la*(1-1/s)*u + Z1*(1-1/u)*(u-u1) + Y*Z1/M*(1-1/u1)*(u1-v)              # without ln c
    F1 = -la*(1-1/s)*(ze*u1+(1-ze)*u)
    rhs = g*Y*(ph - v + 1 - rho*cc - (1-om)*F2 - om*F1)                          # the logarithms cancel: ln rho = ln phi - ln v
    print('V\' = gY[ phi - v + 1 - rho c - (1-w)F2 - w F1 ], difference:', sp.simplify(dV-rhs))
    lam, w = sp.symbols('lambda omega', positive=True); a = c+e
    P = 1/(lam+a) + c/((lam+a)*(lam+d)); num = sp.expand((w**2+a**2)*(w**2+d**2)*sp.re(sp.expand_complex(P.subs(lam, sp.I*w))))
    print('Re P^(iw)*(w^2+a^2)(w^2+d^2) - [a d (c+d) + e w^2] =', sp.simplify(num-(a*d*(c+d)+e*w**2)))

def numeric(rng, nets=1500, states=300, factor=1.0, rising=True):
    """largest V'/scale; factor scales the weights of G(z1), G(z2) (1 = theorem)"""
    bad = 0; worst = -np.inf
    for _ in range(nets):
        n = rng.integers(1, 6); W = np.exp(rng.normal(size=(n, n))*1.5)*(rng.random((n, n)) < .6) + np.roll(np.eye(n), 1, 0)*rng.exponential(size=(n, 1))
        ly = np.exp(rng.normal(size=(4, n))*rng.choice([.5, 1.5, 3])); ly /= ly.sum(0); X, Y, Z1, Z2 = ly
        ze = Z1/(Z1+Z2); pi = ze*rng.choice([0, 1, .5, .99])*np.ones(n) if rising else ze+(1-ze)*rng.random(n)*.9
        g = X*(W@Y)/Y; a = g*Y/Z1; e = pi*a; c = a-e; d = c*Z1/Z2                  # equilibrium prescribed, rates follow
        beta = X[:, None]*W*Y[None, :]                                           # c_i with equal row and column sums
        L = np.diag(beta.sum(1))-beta.T; ci = np.linalg.svd(L)[2][-1]; ci = np.abs(ci)
        M, N = Z1+Z2, Y+Z1+Z2; la = M/N; w1 = factor*Y*Z1/M*(1-pi/ze); w2 = factor*Z1*(1-pi/ze)*a/c
        q = np.exp(rng.normal(size=(states, 4, n))*rng.choice([.05, .3, 1, 3], size=(states, 1, 1)))*ly; q /= q.sum(1, keepdims=True); x, y, z1, z2 = q.transpose(1, 0, 2)
        f = y@W.T; t = [la*(1-X/x)*(e*z1+d*z2), -la*(1-X/x)*x*f, (1-Y/y)*x*f, -(1-Y/y)*g*y, w1*(1-Z1/z1)*g*y, -w1*(1-Z1/z1)*a*z1, w2*(1-Z2/z2)*c*z1, -w2*(1-Z2/z2)*d*z2]
        dV = sum((ci*k).sum(1) for k in t); sc = sum((ci*np.abs(k)).sum(1) for k in t); r = (dV/sc).max(); worst = max(worst, r); bad += r > 1e-10
    return bad, worst

if __name__ == '__main__':
    symbolic(); rng = np.random.default_rng(seed)
    for f, up, name in ((1, True, 'weights of the theorem, e <= d'), (.5, True, 'control: half weights'), (2, True, 'control: double weights'), (4, True, 'control: fourfold weights')):
        b, w = numeric(rng, factor=f, rising=up); print(f'{name}: {b} of 1500 networks with V\' > 0, largest V\'/scale {w:.2e}')
