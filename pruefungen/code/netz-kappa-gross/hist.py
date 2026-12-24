"""[N], row (a) with nu >= kappa: (Z) for random past x(t) (piecewise constant), exact exponential integrals."""
import numpy as np
rng = np.random.default_rng(4); H = lambda q: q - 1 - np.log(q)
for lab in ('as proved', 'control nu < kappa, (a) violated'):
    bad = tot = 0; w = 9
    while tot < 60000:
        al, ga, de = np.exp(rng.uniform(-3, 3, 3)); ka = ga * (1 + np.exp(rng.uniform(-3, 3))); r, m = al + ka, al + ga; G = r * ga / m
        nu = ka * (1 + rng.choice([0, 1]) * np.exp(rng.uniform(-3, 3))) if lab == 'as proved' else ka * rng.random() * .3
        if lab != 'as proved' and de * (ka - nu) <= 3 * G * (nu + de): continue
        p1, p2 = np.sort(np.roots([1, -(m + ka + de), m * (G + de)]).real); 
        # K-hat = [k(l+m) - m(G-ka)]/((l+p1)(l+p2))
        k = nu - ka; num = lambda L: k * (L + m) - m * (G - ka); ks = np.array([num(-p1) / (p2 - p1), num(-p2) / (p1 - p2)]); ps = np.array([p1, p2])
        HH = nu - de * (ks / ps).sum(); assert abs(HH - G * (nu + de) / (G + de)) < 1e-6 * HH
        P = np.exp(rng.uniform(-4, 4)); R = 1 + P; n = 12
        T = np.r_[0, np.sort(rng.exponential(rng.choice([.2, 1, 5]) / p1, n))]; S = np.minimum(R, np.exp(rng.normal(0, rng.choice([.3, 2]), n + 1))); s = min(R, np.exp(rng.normal(0, rng.choice([.3, 2]))))
        w_ = np.array([np.r_[np.exp(-p * T[:-1]) - np.exp(-p * T[1:]), np.exp(-p * T[-1])] / p for p in ps]); wt = ks @ w_          # measure K dtau on the pieces
        assert lab != 'as proved' or (wt > -1e-12 * abs(ks).max() / p1).all()
        lhs = de / (HH * P) * (wt * (H(s) - H(S))).sum(); rhs = H(1 / s) + (1 - 1 / s) * (nu * (s - 1) - de * (wt * (S - 1)).sum()) / (HH * P)
        q = (rhs - lhs) / (abs(lhs) + abs(rhs) + 1e-9); tot += 1; bad += q < -1e-9; w = min(w, q)
    print(f"[N](a) {lab}: {tot} histories, (Z) violated {bad}, lowest relative {w:.2e}")
