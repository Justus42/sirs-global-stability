"""Section 2b of SATZ.md (closed cities, no births and deaths), own code. Exact part, then mixed networks open (A)/(B)/(C) + closed.
Usage: closed.py SEED"""
import sys, time
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
if sys.argv[1] == "1":
    la, w = sp.symbols("lambda omega", positive=True); al, ka, ga, de, nu, Jh = sp.symbols("al ka ga de nu Jh", positive=True); xh = sp.symbols("xh")
    r, B0 = al + ka, de + nu
    ah = Jh / (la + r); yh = al * ah / (la + ga)
    sol = sp.solve(sp.Eq(la * xh, -nu * xh - de * (xh + ah + yh) - Jh), xh)[0]
    P = (la + r + de + de * al / (la + ga)) / (la + B0)
    print("P:", sp.simplify(-sol / Jh * (la + r) - P) == 0, " G0:", sp.simplify((-sol / Jh).subs(la, 0) - (r + de + de * al / ga) / (r * B0)) == 0)
    v = sp.expand_complex(P.subs(la, sp.I * w)); re = sp.re(v)
    d = sp.simplify(sp.expand_complex(((sp.I * w + r + de + de * al * (ga - sp.I * w) / (ga**2 + w**2)) * (B0 - sp.I * w))).as_real_imag()[0] - (B0 * (r + de) + w**2 + de * al * (B0 * ga - w**2) / (ga**2 + w**2)))
    print("Re P formula:", d == 0, "  B0 r - de al has only positive terms:", sp.expand(B0 * r - de * al))
def ratios(x, la, ly, WA, WI):
    """J_i/a_i and a_i/y_i from logarithms, no underflow of a or y"""
    da, dy = np.exp(np.minimum(la[None, :] - la[:, None], 690)), np.exp(np.minimum(ly[None, :] - la[:, None], 690))
    return x * (WA * da + WI * dy).sum(1), np.exp(np.minimum(la - ly, 690))

rng = np.random.default_rng(int(sys.argv[1])); t0 = time.time(); n = far = neig = stopped = low = lowfar = 0; top = -9; zero_ok = True
while time.time() - t0 < 40:
    m = rng.integers(2, 6); L = rng.choice([1., 2., 3.]); E = lambda: np.exp(rng.uniform(-L, L, m)); on = lambda q: rng.random(m) < q
    al, ka, ga, de, nu, mu = E(), E() * on(.7), E(), E(), E() * on(.7), .3 * E(); da, dy, et = E() * on(.6), E() * on(.8), E() * on(.6)
    kind = rng.choice(["Z", "A", "B", "C"], m); kind[0] = "Z"; Lam = E()
    for i, k in enumerate(kind):
        if k in "ZA": da[i] = dy[i] = et[i] = 0
        if k == "Z": mu[i] = Lam[i] = 0
        if k == "C": de[i] = 0
        if k in "AC" and rng.random() < .3: ga[i] = 0
        if k == "A" and rng.random() < .2: ka[i] = ga[i] = nu[i] = 0
        if k == "B":
            if ka[i] * (al[i] + ka[i] + da[i]) > ka[i] * (ga[i] + dy[i]) + al[i] * ga[i]: ka[i] = 0
            if rng.random() < .5: nu[i] = 0
            else: et[i] = 0
    Z = kind == "Z"; r, rho, e = al + ka + mu + da, ga + mu + dy, de + mu + et; K = E()
    mz = np.where(Z, 1, mu)
    X = np.where(Z, de * K / (de + nu), Lam * e / ((mz + nu) * e - de * nu)); cz = (ka + ga * al / rho) / r
    G0 = np.where(Z, (1 + de / r * (1 + al / rho)) / (de + nu), (1 - de * cz / e) / (mz + nu - de * nu / e))
    WA, WI = [np.exp(rng.uniform(-L, L, (m, m))) * (rng.random((m, m)) < .5) for _ in range(2)]
    for i in range(m): (WI if rng.random() < .5 else WA)[(i + 1) % m, i] += np.exp(rng.uniform(-L, L))
    M = WA / r + WI * al / (r * rho); R0 = 1 + np.exp(rng.uniform(-2, 3)) if rng.random() < .85 else rng.uniform(.3, .95)
    f = R0 / abs(np.linalg.eigvals(X[:, None] * M)).max(); WA, WI, M = WA * f, WI * f, M * f
    J = X / G0 * .99
    for _ in range(8000):
        F = M @ J; Jn = X * F / (1 + G0 * F); ok = np.max(abs(Jn - J) / (J + 1e-300)) < 1e-13; J = Jn
        if ok or R0 < 1 and J.max() < 1e-13: break
    if R0 < 1: J = 0 * J
    a = J / r; y = al * a / rho; x = X - G0 * J; z = (ka * a + ga * y + nu * x) / e; Eq = np.concatenate([x, a, y, z])

    t1 = time.time()

    def rhs(t, S):
        if time.time() - t1 > 4: raise TimeoutError
        x, la, ly, z = S.reshape(4, m); a, y = np.exp(la), np.exp(ly); qa, qy = ratios(x, la, ly, WA, WI); J = x * (WA @ a + WI @ y)
        return np.concatenate([Lam - (mu + nu) * x + de * z - J, qa - r, al * qy - rho, ka * a + ga * y + nu * x - e * z])

    F = WA @ a + WI @ y; d = np.diag; O = np.zeros((m, m)); x_ = d(x)
    Jc = np.block([[d(-(mu + nu) - F), -x_ @ WA, -x_ @ WI, d(de)], [d(F), x_ @ WA - d(r), x_ @ WI, O], [O, d(al), -d(rho), O], [d(nu), d(ka), d(ga), -d(e)]])
    # restrict to perturbations keeping K_i in closed cities: eliminate z_i there
    T = np.eye(4 * m)
    for i in np.where(Z)[0]: T[3 * m + i, [i, m + i, 2 * m + i]] = -1
    keep = [k for k in range(4 * m) if not (k >= 3 * m and Z[k - 3 * m])]
    lam = np.linalg.eigvals((Jc @ T[:, keep])[keep]).real.max(); slow = -lam; neig += 1; top = max(top, lam / np.abs(np.diag(Jc)).min())
    if slow < 1e-6: continue
    S = rng.dirichlet([.5] * 4, m).T * np.exp(rng.uniform(-3, 1.5)); S = np.maximum(S, 1e-12); S[1:3] *= np.exp(-rng.uniform(0, 12)); S[:, Z] *= (K / S.sum(0))[Z]
    S[1:3] = np.log(S[1:3])
    try: s = solve_ivp(rhs, (0, 45 / slow + 40 / min(mz.min(), 1)), S.ravel(), method="LSODA", rtol=1e-9, atol=1e-11)
    except TimeoutError: stopped += 1; continue
    end = s.y[:, -1].copy(); end[m:3 * m] = np.exp(end[m:3 * m]); bad = not np.max(abs(end - Eq) / (Eq + 1e-3 * Eq.max())) <= 1e-3   # nan counts as elsewhere
    if R0 > 1: n += 1; far += bad
    else: low += 1; lowfar += bad
print(f"closed seed {sys.argv[1]}: R0>1: {n} mixed networks, elsewhere at the end {far}; R0<1: {low}, elsewhere {lowfar}; stopped {stopped}; largest Re(eigenvalue)/slowest rate {top:.1e} in {neig}")
