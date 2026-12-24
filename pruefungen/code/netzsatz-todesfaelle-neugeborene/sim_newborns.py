"""Networks with deaths AND vaccinated newborns in the original variables (total inflow mu). Own code.
Starts often far below z_m, some with p = 1. Usage: SEED [noinf]  (control: second stage infects nobody, start only in y)"""
import sys, time
import numpy as np
from scipy.integrate import solve_ivp
def ratios(x, la, ly, WA, WI):
    """J_i/a_i and a_i/y_i from logarithms, no underflow of a or y"""
    da, dy = np.exp(np.minimum(la[None, :] - la[:, None], 690)), np.exp(np.minimum(ly[None, :] - la[:, None], 690))
    return x * (WA * da + WI * dy).sum(1), np.exp(np.minimum(la - ly, 690))

rng = np.random.default_rng(int(sys.argv[1])); ctl = len(sys.argv) > 2
t0 = time.time(); cnt = dict(up=0, low=0); far = dict(up=0, low=0); below = p1 = nan = stopped = skipped = etaB = 0
while time.time() - t0 < 45:
    m = rng.integers(1, 5); L = rng.choice([1., 2., 3.]); e_ = lambda: np.exp(rng.uniform(-L, L, m)); on = lambda q: rng.random(m) < q
    al, ka, ga, de, nu, mu = e_(), e_() * on(.8), e_(), e_(), e_() * on(.7), e_() * .3
    da, dy, et = e_() * on(.6), e_() * on(.8), e_() * on(.6); p = np.where(on(.25), 1., rng.random(m)); kind = rng.choice(["A", "B", "C"], m, p=[.25, .5, .25])
    for i in range(m):
        if kind[i] == "A": da[i] = dy[i] = et[i] = 0
        if kind[i] == "C": de[i] = 0; p[i] = min(p[i], .98)
        if kind[i] == "B":
            if ka[i] * (al[i] + ka[i] + da[i]) > ka[i] * (ga[i] + dy[i]) + al[i] * ga[i]: ka[i] = 0
            if rng.random() < .6: nu[i] = 0
            else: et[i] = 0
    r, rho, e = al + ka + mu + da, ga + mu + dy, de + mu + et
    x0 = mu * (e - p * (mu + et)) / (mu * e + nu * (mu + et)); zm = mu * p / e
    WA = np.exp(rng.uniform(-L, L, (m, m))) * (rng.random((m, m)) < .6); WI = np.exp(rng.uniform(-L, L, (m, m))) * (rng.random((m, m)) < .6)
    if ctl: WI *= 0
    for i in range(m): (WA if ctl else WI)[(i + 1) % m, i] += np.exp(rng.uniform(-L, L))
    K = x0[:, None] * (WA / r + WI * al / (r * rho)); R0 = rng.choice([1 + np.exp(rng.uniform(-2, 3)), rng.uniform(.3, .95)], p=[.8, .2]) if not ctl else 3.
    f = R0 / abs(np.linalg.eigvals(K)).max(); WA, WI = WA * f, WI * f; M = WA / r + WI * al / (r * rho)
    cz = (ka + ga * al / rho) / r; G0 = (1 - de * cz / e) / (mu + nu - de * nu / e)
    J = x0 / G0 * .99
    for _ in range(6000):
        F = M @ J; Jn = x0 * F / (1 + G0 * F); done = np.max(abs(Jn - J) / (J + 1e-300)) < 1e-13; J = Jn
        if done or (R0 < 1 and J.max() < 1e-14): break
    if R0 < 1: J = 0 * J
    a = J / r; y = al * a / rho; x = x0 - G0 * J; z = (mu * p + ka * a + ga * y + nu * x) / e; Eq = np.concatenate([x, a, y, z])

    t1 = time.time()

    def rhs(t, S):                                   # log variables for a and y: they stay positive
        if time.time() - t1 > 4: raise TimeoutError
        x, la, ly, z = S.reshape(4, m); a, y = np.exp(la), np.exp(ly); qa, qy = ratios(x, la, ly, WA, WI); J = x * (WA @ a + WI @ y)
        return np.concatenate([mu * (1 - p) - (mu + nu) * x + de * z - J, qa - r, al * qy - rho, mu * p + ka * a + ga * y + nu * x - e * z])

    x_, a_, y_ = np.diag(x), a, y; F = WA @ a + WI @ y; d = np.diag; O = np.zeros((m, m))
    Jc = np.block([[d(-(mu + nu) - F), -x_ @ WA, -x_ @ WI, d(de)], [d(F), x_ @ WA - d(r), x_ @ WI, O], [O, d(al), -d(rho), O], [d(nu), d(ka), d(ga), -d(e)]])
    slow = -np.linalg.eigvals(Jc).real.max()
    if slow <= 1e-9: skipped += 1; continue
    S = rng.dirichlet([.5] * 4, m).T * np.exp(rng.uniform(-3, 1.5))
    if rng.random() < .7: S[3] *= 0
    S[1:3] *= np.exp(-rng.uniform(0, 12))
    if ctl: S[1] = 1; S[2] = 1
    S[1:3] = np.log(S[1:3])
    if ctl: S[1] = -1e6                              # exp gives 0
    try: s = solve_ivp(rhs, (0, 45 / slow + 40 / mu.min()), S.ravel(), method="LSODA", rtol=1e-8, atol=1e-10)
    except TimeoutError: stopped += 1; continue
    end = s.y[:, -1].copy(); end[m:3 * m] = np.exp(end[m:3 * m])
    k = "up" if R0 > 1 else "low"; cnt[k] += 1; below += (S[3] < zm).any(); p1 += (p == 1).any(); etaB += ((et > 0) & (kind == "B") & (p > 0)).any()
    nan += not np.isfinite(end).all(); far[k] += not np.max(abs(end - Eq) / (Eq + 1e-3 * Eq.max())) <= 1e-3   # nan counts as elsewhere
print(f"seed {sys.argv[1]} {'control' if ctl else 'theorem'}: R0>1: {cnt['up']} networks, elsewhere at the end {far['up']}; R0<1: {cnt['low']}, elsewhere {far['low']}; starts below z_m {below}, with p=1 {p1}, (B) with eta>0 and p>0 {etaB}, skipped {skipped}, stopped by the time limit {stopped}, not finite {nan}")
