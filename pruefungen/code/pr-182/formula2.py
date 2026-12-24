"""PR 182, formula (2): 2 rho = de + nu + f (1+cv^2)/2, against the full compartment matrix with kE latent and kI infectious stages."""
import numpy as np
rng = np.random.default_rng(7)


def stages(R, tE, kE, tI, kI, im, nu, iv):
    """x, E1..EkE, I1..IkI, z, v ; returns f, all eigenvalues, mean and cv^2 of the generation interval"""
    n = kE + kI
    rate = np.r_[np.full(kE, kE / max(tE, 1e-300)), np.full(kI, kI / tI)]
    inf = np.r_[np.zeros(kE), np.ones(kI)]
    de, dv = 1 / im, 1 / iv
    be = R / tI
    x = 1 / R
    j = (1 - x - nu * x / dv) / ((1 / rate).sum() + 1 / de)
    f = j / x
    A = np.zeros((n + 3, n + 3))
    A[0, 0] = -nu - f
    A[0, 1:n + 1] = -be * x * inf
    A[0, n + 1], A[0, n + 2] = de, dv
    A[1, 0] = f
    A[1, 1:n + 1] += be * x * inf
    for i in range(n):
        A[1 + i, 1 + i] -= rate[i]
        A[2 + i, 1 + i] += rate[i]            # last one feeds z
    A[n + 1, n + 1] -= de
    A[n + 2, 0], A[n + 2, n + 2] = nu, -dv
    e = np.linalg.eigvals(A)
    e = np.delete(e, np.argmin(abs(e)))
    m1 = tE + tI * (kI + 1) / (2 * kI)
    m2I = tI ** 2 * (kI + 1) * (kI + 2) / (3 * kI ** 2)
    m1I = tI * (kI + 1) / (2 * kI)
    var = (tE ** 2 / kE if kE else 0) + m2I - m1I ** 2
    return f, e, m1, var / m1 ** 2


Y = 365.25
print("== check of the report's latent example (tE = tI = 3.5 days, one stage each): half-life of the swinging mode, formula (2) in brackets")
for R, im in ((3, Y), (8.2, 3.2 * Y), (8.2, 20 * Y)):
    out = []
    for q in (0, .25, .5, .75, .9):
        nu = q * (R - 1) / im
        f, e, G, c = stages(R, 3.5, 1, 3.5, 1, im, nu, im)
        o = e[(abs(e.imag) > 0) & (abs(e) < .1)]
        out.append("%.1f (%.1f)" % (-np.log(2) / o.real.max(), 2 * np.log(2) / (1 / im + nu + f * (1 + c) / 2)))
    print("R0=%.1f immunity %.0f days, G=%.2f cv2=%.3f: %s" % (R, im, G, c, "  ".join(out)))

print("\n== error of (2) against the size of f*G and of (de, dv, nu)/omega; random models with several stages")
rows = []
for _ in range(20000):
    kE, kI = int(rng.integers(0, 5)), int(rng.integers(1, 6))
    tE, tI = (rng.uniform(.5, 7) if kE else 0.), rng.uniform(1, 10)
    R, im = rng.uniform(1.1, 12), 10 ** rng.uniform(1.8, 4.5)
    iv = im * 10 ** rng.uniform(-1, 1)
    nu = rng.uniform(0, .98) * (R - 1) / iv
    f, e, G, c = stages(R, tE, kE, tI, kI, im, nu, iv)
    w = np.sqrt(f / G)
    o = e[e.imag > 0]
    pred = 1 / im + nu + f * (1 + c) / 2
    if len(o) == 0:
        rows.append((f * G, max(1 / im, 1 / iv, nu) / w, np.nan))
        continue
    l = o[np.argmin(abs(o - (1j * w - pred / 2)))]
    rows.append((f * G, max(1 / im, 1 / iv, nu) / w, -2 * l.real / pred))
r = np.array(rows)
for a, b in ((0, .003), (.003, .01), (.01, .03), (.03, .1), (.1, 3)):
    for c, d in ((0, .1), (.1, .3), (.3, 1), (1, 1e9)):
        k = (r[:, 0] >= a) & (r[:, 0] < b) & (r[:, 1] >= c) & (r[:, 1] < d)
        if k.sum() > 5:
            v = r[k, 2]
            print("f*G in [%.3f,%.3f), max(de,dv,nu)/omega in [%.1f,%.0e): n=%5d  exact/(2) from %6.3f to %6.3f, no swinging mode: %d" % (a, b, c, d, k.sum(), np.nanmin(v), np.nanmax(v), np.isnan(v).sum()))

print("\n== sharpness of the 'less than twofold' remark: R0=8.2, very long immunity, narrow generation interval; ratio of rates just below eradication / no vaccination")
for kE, kI in ((1, 1), (5, 1), (60, 1), (60, 30)):
    out = []
    for q in (0, .9, .98):
        im = 300 * Y
        nu = q * 7.2 / im
        f, e, G, c = stages(8.2, 6.5, kE, .5, kI, im, nu, im)
        o = e[(e.imag > 0)]
        out.append(-o[np.argmin(abs(o - 1j * np.sqrt(f / G)))].real)
    print("cv2=%.3f  rate(q=.9)/rate(0)=%.3f  rate(q=.98)/rate(0)=%.3f   2/(1+cv2)=%.3f" % (c, out[1] / out[0], out[2] / out[0], 2 / (1 + c)))
