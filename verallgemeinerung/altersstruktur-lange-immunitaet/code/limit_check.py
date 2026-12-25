"""Short infections, smooth age curves: does Re z approach -B/(2A) as g grows (Theorem 2)?
Curves are sampled on fine steps; eigenvalues of the full SIRS linearisation, floating point."""
import numpy as np
from steps import eigenvalue

om, n = 40., 320
D = om / n
a = (np.arange(n) + .5) * D


def bump(x, c, v):
    return np.exp(-((x - c) / v) ** 2)


CURVES = {
    "falling b, H rising in between": (1 + 5 * bump(a, 2, 2), .3 + 4 * bump(a, 6, 2), .03, .02),
    "same curves, faster waning": (1 + 5 * bump(a, 2, 2), .3 + 4 * bump(a, 6, 2), .5, .06),
    "H and b both rise, then fall": (1 + 3 * bump(a, 12, 6), 1 + 3 * bump(a, 12, 6), .1, .05),
}
for name, (b, H, w, J) in CURVES.items():
    H = H * np.clip((om - a) / 5, 0, 1)          # nobody contributes at the maximal age
    lam = J * b
    s = np.empty(n); x = 1.
    for k in range(n):                            # reduced model s' = -lam s + w(1-s)
        m, si = lam[k] + w, w / (lam[k] + w)
        s[k] = si + (x - si) * np.exp(-m * D / 2)
        x = si + (x - si) * np.exp(-m * D)
    db = np.gradient(b, D)
    B = H[0] * b[0] ** 2 + D * np.sum(H * b * (w * b + db * s))
    A = D * np.sum(H * b * b * s)
    norm = D * np.sum(H * b * s)
    print(f"{name}: predicted Re z = {-B / (2 * A):+.4f}")
    for g in (50, 200, 800, 3200):
        z0 = -B / (2 * A) + 1j * np.sqrt(J * A / norm * g)
        z, ok = eigenvalue(z0, [D] * n, lam, [g] * n, [w] * n, H)
        print(f"   g = {g:5d}:  z = {z.real:+.4f} {z.imag:+.3f}i  (frequency predicted {z0.imag:.3f})  {ok}")
