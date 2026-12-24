"""Exact check (sympy): which cases of the two public theorems are cases of NetworkSAIRS.convergence?

One group with force of infection F (per susceptible, any number) is enough, because the force is
the same number in both models: sum_j beta_kj I_j = sum_j (beta_kj M_j) (I_j / M_j).
Here: beta_A = beta_I = W, delta_A = delta_I = k, j = A + I (one stage in effect).
  s' = mu - F s - (mu + nu) s + g r,   j' = F s - (k + mu) j,   r' = k j + nu s - (g + mu) r,   s + j + r = 1
"""
import sympy as sp
S, I, R, F, b, d, c, m = sp.symbols("S I R F b d c m", positive=True)

def rates(mu, nu, k, g, s, j):
    r = 1 - s - j
    return mu - F*s - (mu + nu)*s + g*r, F*s - (k + mu)*j

# Guo, Li, Shuai: S' = b - d S - F S, I' = F S - c I with b = (1-p)Lambda, d = dS + theta, c = dI + eps + gamma.
# m is FREE, 0 < m <= min(d, c). M = b / m.
M = b/m
ds, dj = rates(m, d - m, c - m, 0, S/M, I/M)
print("GLS, free m:", sp.simplify(ds*M - (b - d*S - F*S)), sp.simplify(dj*M - (F*S - c*I)))

# Mosquitoes: S_v' = Lamv - F S_v - muv S_v, I_v' = F S_v - muv I_v. Same with b = Lamv, d = c = muv.
Lv, mv = sp.symbols("Lamv muv", positive=True)
M = Lv/m
ds, dj = rates(m, mv - m, mv - m, 0, S/M, I/M)
print("mosquitoes, free m:", sp.simplify(ds*M - (Lv - F*S - mv*S)), sp.simplify(dj*M - (F*S - mv*I)))

# Humans: S' = Lamh - F S - muh S + r2 R, I' = F S - (muh + delt + r1) I, R' = r1 I - (r2 + muh) R.
Lh, mh, dl, r1, r2 = sp.symbols("Lamh muh delt r1 r2", positive=True)
M = Lh/mh
ds, dj = rates(mh, 0, r1, r2, S/M, I/M)
N = S + I + R
e1 = sp.factor(sp.simplify(ds*M - (Lh - F*S - mh*S + r2*R)))
e2 = sp.factor(sp.simplify(dj*M - (F*S - (mh + dl + r1)*I)))
print("humans: errors", e1, "and", e2, "-> zero iff N = Lamh/muh and delt = 0")

# R0: the matrix of the entry in the scaled model, and F V^-1 of the source, are similar by diag(M).
bi, bj, di, cj, be, al = sp.symbols("b_i b_j d_i c_j beta alpha", positive=True)
W = be*bj/m
ng = m/di*(W/(al + cj) + W*al/((al + cj)*cj))
print("GLS, R0 entries:", sp.simplify(ng*(bi/m)/(bj/m) - be*(bi/di)/cj))
bh, bv = sp.symbols("betah betav", positive=True)
Nh = Lh/mh                                     # humans i, mosquitoes with free m
a12 = 1*(bv*Lv/m)*(1/(al + mv) + al/((al + mv)*mv))
a21 = (m/mv)*(bh*Nh)*(1/(al + r1 + mh) + al/((al + r1 + mh)*(r1 + mh)))
print("Ross-Macdonald, R0^2:", sp.simplify(a12*a21 - bh*bv*Lh*Lv/(mh*mv**2*(mh + r1))))
