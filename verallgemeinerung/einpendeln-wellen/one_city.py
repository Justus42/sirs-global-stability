"""One city: damping law, controls, tables of tempo, number and height of waves with and without vaccination."""
import numpy as np
from model import Sairs, sirs, equilibrium, jacobian
Y = 365.25
rng = np.random.default_rng(1)

print("== control: stage pair al=ka=ga, share 1/2 has the spectrum of plain SIRS, and rhs vanishes at the equilibrium")
worst = 0
for _ in range(300):
    R0, d, im, q = rng.uniform(1.2, 9), rng.uniform(3, 14), rng.uniform(60, 3000), rng.uniform(0, .9)
    nu = q * (R0 - 1) / im
    s = sirs(R0, d, im, nu)
    W, ga, de, n = np.array([[R0 / d]]), np.array([1 / d]), np.array([1 / im]), np.array([nu])
    e1 = np.linalg.eigvals(jacobian(W, ga, de, n, equilibrium(W, ga, de, n)))
    e2 = s.eig()
    worst = max(worst, max(np.abs(e2 - l).min() / abs(l) for l in e1),
                np.abs(np.array(s.rhs(0, [np.log(s.eq[0]), np.log(s.eq[1]), s.eq[2], s.eq[3]])) * d).max())
print("largest relative deviation %.1e" % worst)

print("\n== law: 2 rho = 1/imm + nu + c f, c = (1+cv^2)/2, f = force of infection; ratio exact/law, only clear swings (|Im| > 3 |Re|)")
for d in (7, 1, .1):
    rat = []
    for _ in range(3000):
        r, g = rng.uniform(.5, 5, 2) / d
        p = rng.uniform(.1, 1)
        R0, im, iv = rng.uniform(1.3, 9), rng.uniform(300, 3000), rng.uniform(200, 3000)
        nu = rng.uniform(0, .8) * (R0 - 1) / iv
        s = Sairs(R0, p * r, (1 - p) * r, g, 1 / im, nu, 1 / iv, rng.uniform(0, 1))
        e = s.eig()
        o = e[np.abs(e.imag) > 3 * np.abs(e.real)]
        if len(o):
            rat.append(-2 * o.real.max() / (1 / im + nu + (1 + s.cv2) / 2 * s.f))
    print("infection about %4.1f days: n=%d  min %.4f  max %.4f" % (d, len(rat), min(rat), max(rat)))


def peaks(s, sol):
    I = np.exp(sol.y[0]) + np.exp(sol.y[1])
    Is = s.eq[0] + s.eq[1]
    k = np.where((I[1:-1] > I[:-2]) & (I[1:-1] >= I[2:]))[0] + 1
    return sol.t, I, Is, k


SC = [("Grippe-artig", 1.28, 4.8, 7 * Y), ("mittel", 3., 7., Y), ("Covid-artig, 9 Monate", 8.2, 7., .75 * Y),
      ("Covid-artig, 3,2 Jahre", 8.2, 7., 3.2 * Y)]
print("\n== waves from 1 infected per million, all others susceptible; vaccination at constant rate from day 0")
print("q = share of the eradicating vaccination rate; doses = doses per 100 people and year at the equilibrium")
print("half = days until small swings halve; per = days per wave; n = later peaks above 1.2 x equilibrium; T20 = years until within 20 %")
print("peaks = 1st, 2nd, 3rd, 4th peak in % infected at once; low = deepest trough in %")
print("%-24s %4s %6s %6s %6s %4s %6s %7s  %-28s %8s" % ("scenario", "q", "doses", "half", "per", "n", "T20", "equil%", "peaks", "low"))
rows = []
for name, R0, d, im in SC:
    for q in (0, .25, .5, .75, .9):
        nu = q * (R0 - 1) / im
        s = sirs(R0, d, im, nu)
        e = s.eig()
        o = e[np.abs(e.imag) > 0]      # swinging modes; with equal protection the third is a mere exchange between the immune compartments; otherwise see checks.py
        l = o[np.argmax(o.real)] if len(o) else e[np.argmax(e.real)]
        per = 2 * np.pi / abs(l.imag) if l.imag else np.inf
        t, I, Is, k = peaks(s, s.run(40 * Y if im < 5 * Y else 120 * Y))
        k1 = k[I[k] > 1.02 * Is]
        n = (I[k[1:]] > 1.2 * Is).sum()
        off = np.where(np.abs(I / Is - 1) > .2)[0]
        low = I[k[0]:].min()
        print("%-24s %4.2f %6.0f %6.0f %6.0f %4d %6.1f %7.3f  %-28s %8.1e" % (name, q, 100 * nu * s.x * Y, np.log(2) / -l.real, per, n,
              t[off[-1]] / Y, 100 * Is, " ".join("%.2f" % (100 * I[j]) for j in k1[:4]), 100 * low))

print("\n== vaccination starts at the first peak instead (Covid-like 9 months, middle)")
for name, R0, d, im in SC[1:3]:
    s0 = sirs(R0, d, im)
    sol = s0.run(3 * Y)
    t, I, Is, k = peaks(s0, sol)
    for q in (0, .5, .75, .9):
        s = sirs(R0, d, im, q * (R0 - 1) / im)
        so2 = s.run(40 * Y, start=sol.y[:, k[0]])
        t, I, Is, k2 = peaks(s, so2)
        off = np.where(np.abs(I / Is - 1) > .2)[0]
        print("%-24s q=%.2f  later peaks above 1.2x: %d  T20 %.1f years  peaks %s  low %.1e" % (name, q, (I[k2] > 1.2 * Is).sum(), t[off[-1]] / Y,
              " ".join("%.2f(day %d)" % (100 * I[j], t[j]) for j in k2[:4]), 100 * I.min()))

print("\n== vaccine protection lasts shorter / longer than protection after infection: days until small swings halve (swings only; the slower rest is in checks.py)")
for name, R0, d, im in SC[1:]:
    for fac in (.5, 1, 2, 5):
        out = []
        for q in (0, .25, .5, .75):
            s = sirs(R0, d, im, q * (R0 - 1) / (im * fac), im * fac)
            e = s.eig()
            o = e[np.abs(e.imag) > 0]
            out.append("%5.0f" % (np.log(2) / -o.real.max()) if len(o) else "  -  ")
        print("%-24s vaccine x%.1f: q=0,.25,.5,.75 -> %s" % (name, fac, " ".join(out)))

print("\n== later peaks never higher than earlier ones?  random SIRS starts (theorem) and SAIRS starts (no theorem)")
for kind in ("SIRS", "SAIRS"):
    bad = tot = 0
    for _ in range(400):
        R0, d, im = rng.uniform(1.2, 9), rng.uniform(3, 14), rng.uniform(60, 1500)
        nu = rng.uniform(0, .8) * (R0 - 1) / im
        if kind == "SIRS":
            s = sirs(R0, d, im, nu)
        else:
            s = Sairs(R0, *(rng.uniform(.3, 3, 3) / d), 1 / im, nu, None, rng.uniform(0, 1))
        i0, z0 = 10 ** rng.uniform(-6, -1), rng.uniform(0, .8)
        st = [np.log(i0 / 2), np.log(i0 / 2), z0, 0.]
        t, I, Is, k = peaks(s, s.run(12 * im + 2000, start=st))
        p = I[k][I[k] > 1.001 * Is]
        tot += max(len(p) - 1, 0)
        bad += (np.diff(p) > 1e-6 * p[:-1]).sum()
    print("%s: %d pairs of successive peaks, %d increasing" % (kind, tot, bad))

print("\n== two equal stages, only the second infectious (cv^2 = .5), mean generation interval 7 days: days until small swings halve, q=0,.25,.5,.75,.9; in brackets law (2)")
for name, R0, im in (("R0 3, 1 year", 3., Y), ("R0 8.2, 3.2 years", 8.2, 3.2 * Y), ("R0 8.2, 20 years", 8.2, 20 * Y)):
    out = []
    for q in (0, .25, .5, .75, .9):
        nu = q * (R0 - 1) / im
        s = Sairs(R0, 2 / 7, 0., 2 / 7, 1 / im, nu, None, 0.)
        e = s.eig()
        out.append("%.0f (%.0f)" % (np.log(2) / -e[np.abs(e.imag) > 0].real.max(), 2 * np.log(2) / (1 / im + nu + .75 * s.f)))
    print("%-18s cv2=%.2f G=%.1f  %s" % (name, s.cv2, s.G, "  ".join(out)))
