"""Exact check, rational numbers only, of the chain of formulas in SATZ.md, sections 3 to 6.

For random rational rates, R0, q and states: V' is differentiated from the original model with births, with (xi, xi') as two
extra coordinates.  It must equal (1-q) E0 + q E1 - (delta/l) Q + (terms with the decaying part omega), with Q >= 0 in every
regime where SATZ.md claims it.  Then (6), (7), (8) and "affine in M" are compared with E0, E1 themselves.
A rational identity that holds at hundreds of random points of this size is an identity.  Last lines: planted errors must be found.
"""
import random
from collections import Counter

from model import F, Reduced, original_field, paper_R0

rnd = random.Random(20261222)
count = Counter()


def q_(lo=1, hi=60):
    return F(rnd.randint(lo, hi), rnd.randint(1, 30))


def rates(side):
    """rates with nu + mu = Gamma * (rational square), so that sqrt(nu) in Lemma 1 (v) is rational"""
    while True:
        al, ga = q_(), q_()
        m = al + ga
        ka = m / ga - al                                   # this is Gamma = 1
        w = F(rnd.randint(0, 40), rnd.randint(1, 25))
        nu = w * w
        if ka < 0 or (ka >= 1) != (side == 'k>=g'):
            continue
        mu = min(ka, ga, nu) * rnd.choice([F(0), F(1, 3), F(1), F(rnd.randint(0, 9), 9)])
        c = q_()
        return tuple(c * t for t in (al, ka - mu, ga - mu, q_(), nu - mu, mu)), w


def forms(M, w):
    """name -> (type, mu, S as coefficients of xi'^2, xi xi', xi^2; claimed domain)"""
    m, k, d, n, A, e, D = M.m, M.ka, M.de, M.nu, M.A, M.e0, M.D0
    ab = lambda a, b: (-(b + a * e) / 2, -a * D, -b * D / 2)
    add = lambda s, t: tuple(x + y for x, y in zip(s, t))
    f = lambda c: (c * e, F(0), c * e * D)
    out = {'(0)': ('mu', F(0), ab(-M.Z0, M.b1), n >= 1 and M.c1 <= 0),
           '(muhat)': ('mu', d * (1 - n) / A, ((k - n) / 2, m * (1 - n), (e * m * (1 - n) + D * (k - n)) / 2), k >= 1 and n < 1),
           '(*)': ('*', F(0), ab(F(0), M.b2), M.b2 <= 0),
           '(mu1)': ('mu', d * (1 + d) * M.c1 / (A * e * e), add(ab(-M.Z0, M.b1), f(M.c1 / e**2)), n >= 1 and M.c1 > 0)}
    N = n * ((m + k - 1)**2 / (1 + d) - (1 - k)) + k * e >= m * (1 - 2 * w)
    out['(delta/A)'] = ('mu', d / A, add(add(ab(-M.Z0, M.b1), f(1 / (1 + d))), (F(0), 2 * m * (1 - w), F(0))), N and n > 0)
    return out


def energy(M, g, e, v, z, typ, mu, which, slip=False):
    """E0 (which = 0) or E1 as written in SATZ.md, section 5"""
    d, l, P = M.de, M.l, M.P
    s, u, xh = g * g, g * g - 1, l * (g * g - 1)
    psi = (d * u + 2 * (g - 1)) / (1 + d)
    zeta, n = d * (z - M.zs), M.nu * l
    p = z - M.zs - M.Z0 * xh
    ys = M.al / M.m
    ww = v * ys - ys + ys * M.h * xh
    if slip:
        zeta = -zeta
    if which == 0:
        return e * (u - s * psi) + psi - u + psi * (zeta - n * u) - d * u * p + mu * u * u / P
    rho = v / e
    th1 = p if typ == 'mu' else (1 + M.Z0) * p + M.Z0 * ww / ys
    return v * (u - s * psi) + 2 + psi - s * rho - 1 / rho + psi * (zeta - n * u) - d * u * th1 + (mu * u * u / P if typ == 'mu' else 0)


def derivative(M, w, state, g, xi, dxi, form, slip=False):
    """V' for one form used for both S0 and S1, by the chain rule from the original field, minus its predicted value + Q"""
    typ, mu, (c2, c11, c0), _ = form
    S, A, I = state
    fld = original_field(M.par, M.bA, M.bI, S, A, I, 1 - S - A - I)
    dx, da, dy = (t * M.unit / M.Gamma for t in fld[:3])
    a, y = A * M.unit, I * M.unit
    as_, ys, q = M.ga / M.m, M.al / M.m, M.q
    s, u = g * g, g * g - 1
    psi = (M.de * u + 2 * (g - 1)) / (1 + M.de)
    xh, zh, yh = M.deviations(S, A, I)
    ddxi = xh - M.e0 * dxi - M.D0 * xi
    dS = 2 * c2 * dxi * ddxi + c11 * (dxi * dxi + xi * ddxi) + 2 * c0 * xi * dxi
    Vd = (1 - as_ / a) * da + q / (M.al * as_) * (1 - ys / y) * dy + psi * dx + M.de / M.l * dS
    # decaying part omega = (what the state has) - (what xi explains), SATZ.md (2)
    om1 = zh - (M.nu - M.ka) * dxi - M.m * (M.nu - 1) * xi
    om2 = yh + M.al * (dxi + M.A * xi)
    e, v, z = a / as_, y / ys, zh + M.zs
    E = (1 - q) * energy(M, g, e, v, z, typ, mu, 0, slip) + q * energy(M, g, e, v, z, typ, mu, 1, slip)
    if typ == '*':                       # E0 always uses p; use the form (*) for E1 only, so compare at q = 1
        assert q == 1
        tail = (1 + M.Z0) * om1 + M.Z0 * om2 / ys
    else:
        tail = om1
    Q = -(Vd - E - M.de / M.l * xh * tail) * M.l / M.de
    # what the proof of Lemma 1 says Q is
    c = M.c1
    want = {'(0)': M.Z0 * ddxi**2 - c * dxi**2,
            '(muhat)': (M.e0 * (M.ka - M.nu) - M.m * (1 - M.nu)) * dxi**2 + M.D0 * M.m * (1 - M.nu) * xi**2,
            '(*)': -M.b2 * M.e0 * dxi**2,
            '(mu1)': M.Z0 * ddxi**2 + c / M.e0**2 * (ddxi + M.D0 * xi)**2,
            '(delta/A)': (w * ddxi + M.D0 * xi)**2 / (1 + M.de)
            + ((M.e0**2 - 2 * M.D0 * (1 - w)) / (1 + M.de) - c) * dxi**2}
    return Q, want


def main():
    bad = Counter()
    slips = Counter()
    for trial in range(1500):
        par, w = rates(rnd.choice(['k>=g', 'k<g']))
        G = 1 + q_() * rnd.choice([F(1, 20), F(1), F(20)])       # sqrt(R0)
        M0 = Reduced(par, G * G, F(1))
        # equilibrium and R0 against the paper
        xs, as_, ys = M0.eq
        for q in (F(0), F(1), F(rnd.randint(1, 9), 10)):
            M = Reduced(par, G * G, q)
            bad['equilibrium'] += any(original_field(par, M.bA, M.bI, *M.eq, 1 - sum(M.eq)))
            bad['R0 of the paper'] += paper_R0(par, M.bA, M.bI) != G * G
            bad['R0 - 1 = 1/(h l), a* + y* = 1, total'] += M.P * M.h * M.l != 1 or (M.eq[1] + M.eq[2]) * M.unit != 1 or M.de * M.zs != 1 + M.nu * M.l
        count['rates'] += 1
        # state: rational g = sqrt(x/x*) in (0, G], then a, y anywhere (identities do not need z >= 0)
        g = G * F(rnd.randint(1, 50), 50)
        S = xs * g * g
        A, I = as_ * q_(), ys * q_()
        xi, dxi = q_() - 1, q_() - 1
        for name, form in forms(M0, w).items():
            if name == '(delta/A)' and M0.nu == 0:
                continue
            for q in ((F(1),) if form[0] == '*' else (F(0), F(1), F(1, 3))):
                M = Reduced(par, G * G, q)
                Q, want = derivative(M, w, (S, A, I), g, xi, dxi, form)
                bad[f'V\' = E - Q + omega terms, form {name}'] += Q != want[name]
                if form[3]:
                    count[f'form {name} in its domain'] += 1
                    bad[f'Q >= 0 in the claimed domain, form {name}'] += Q < 0
                slips['wrong sign of zeta found'] += derivative(M, w, (S, A, I), g, xi, dxi, form, True)[0] != want[name]
                slips['cases'] += 1
        # E0, E1 on the segment of fixed x, rho: affine, and (6), (7), (8) at the ends
        M, d, l, P, th = M0, M0.de, M0.l, M0.P, M0.th
        rho, x = q_(), l * g * g
        T, u = M.total - x, g * g - 1
        at = lambda t: (t * (1 / (M.ga / M.m + rho * M.al / M.m)), rho * t / (M.ga / M.m + rho * M.al / M.m), T - t)
        for typ, mu in (('mu', F(rnd.randint(0, 20), 20)), ('*', F(0))):
            def E(which, t):
                e, v, z = at(t)
                if t == 0:                    # rho is kept by hand, e = v = 0
                    eps = F(1)
                    e1, v1, z1 = at(eps)
                    e2, v2, z2 = at(2 * eps)
                    return 2 * energy(M, g, e1, v1, z1, typ, mu, which) - energy(M, g, e2, v2, z2, typ, mu, which)
                return energy(M, g, e, v, z, typ, mu, which)
            for which in (0, 1):
                t1, t2, t3 = F(1), F(2), F(7, 2)
                bad['affine in M'] += (E(which, t3) - E(which, t1)) * (t2 - t1) != (E(which, t2) - E(which, t1)) * (t3 - t1)
            # sqrt(s rho) - 1/sqrt(rho) squared is s rho - 2 g + 1/rho
            bad['(6) E1'] += E(1, F(0)) != -(g * g * rho - 2 * g + 1 / rho) - (g - 1)**2 * (g + 1) * (2 - mu * (g + 1)) / P
            N = (g + 1)**2 - g * g / (1 + d)
            X = 1 - (1 - th) * u / P + th / P
            beta = ((g + 1)**2 * (1 - mu) - th * g * g) / P
            bad['T = (1+delta) X/delta'] += T != (1 + d) * X / d
            bad['T N >= X (g+1)^2 (for X >= 0)'] += X >= 0 and T * N < X * (g + 1)**2
            if T != 0:
                e, v, _ = at(T)
                extra = -d * M.Z0 * u * (v - T) if typ == '*' else 0
                bad['(8)'] += E(1, T) != -(g - 1)**2 * (v * N + beta - 1) - (g * rho - 1)**2 / rho + extra
                slips['wrong beta found'] += E(1, T) != -(g - 1)**2 * (v * N + beta) - (g * rho - 1)**2 / rho + extra
                if typ == 'mu':
                    bad['(7)'] += E(0, T) != -(g - 1)**2 * (e * N + beta)
                    bad['(6) E0'] += E(0, F(0)) != -(g - 1)**2 * (P + 2 * (g + 1) - mu * (g + 1)**2) / P

    for name, n in sorted(count.items()):
        print(f'{name}: {n}')
    for name, n in sorted(bad.items()):
        print(f'{"ok   " if n == 0 else "WRONG"} {name}: {n} failures')
    for name, n in sorted(slips.items()):
        print(f'control, {name}: {n}')


if __name__ == '__main__':
    main()
