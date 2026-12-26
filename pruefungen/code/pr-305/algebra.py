"""Reviewer's own symbolic checks for pull request 305 (written from the model equations in HERLEITUNGEN.md)."""
import sympy as sp

# ---------- status-based model, Theorem 1 ----------
S1, S2, I1, I2, X1, X2, Y1, Y2 = sp.symbols("S1 S2 I1 I2 X1 X2 Y1 Y2", positive=True)
b1, b2, g1, g2, w1, w2, s12, s21 = sp.symbols("b1 b2 g1 g2 w1 w2 s12 s21", positive=True)
m = sp.symbols("m", nonnegative=True)
dS1 = m*(1-S1) + w1*(1-S1-I1) - b1*I1*S1 - s21*b2*I2*S1
dS2 = m*(1-S2) + w2*(1-S2-I2) - b2*I2*S2 - s12*b1*I1*S2
at = lambda e: e.subs({S1: X1, S2: X2, I1: Y1, I2: Y2}, simultaneous=True)
x, y = sp.Matrix([S1-X1, S2-X2]), sp.Matrix([I1-Y1, I2-Y2])
B = sp.Matrix([[w1+b1*X1, s21*b2*X1], [s12*b1*X2, w2+b2*X2]])
D = sp.diag(m+w1+b1*I1+s21*b2*I2, m+w2+b2*I2+s12*b1*I1)
lin = sp.Matrix([dS1-at(dS1), dS2-at(dS2)]) + D*x + B*y
print("status: x' = -Dx - By:", sp.expand(lin) == sp.zeros(2, 1))
P = sp.diag(s12*X2*b1, s21*X1*b2)*B.inv()
print("status: P symmetric:", sp.simplify(P-P.T) == sp.zeros(2))
print("status: PB = diag(k b):", sp.simplify(P*B-sp.diag(s12*X2*b1, s21*X1*b2)) == sp.zeros(2))
print("status: det P - k1 b1 k2 b2/det B =", sp.simplify(P.det()-s12*X2*b1*s21*X1*b2/B.det()))
print("status: det B with w=0:", sp.factor(B.det().subs({w1: 0, w2: 0})))
r = sp.symbols("r", positive=True)
print("status: f'(r) =", sp.factor(sp.diff(4*r/(1+r)**2, r)), "  f(s)-s =", sp.factor(4*r/(1+r)**2-r))
# invasion <=> positivity of the linear system (numerators by Cramer's rule)
o1, o2, R1, R2 = sp.symbols("o1 o2 R1 R2", positive=True)      # o = m+w, G = g+m, b = R G, g+o = G+w
G1, G2 = sp.symbols("G1 G2", positive=True)
c1, c2 = G1+o1-m, G2+o2-m
num1 = o1*(1-1/R1)*c2 - s21*R2*G2/R1*o2*(1-1/R2)
i2 = o2*(1-1/R2)/c2
print("status: 1 invades E2 <=> I1*>0, difference:",
      sp.simplify(num1/c2 - (o1*(1-1/R1) - s21*R2*G2*i2/R1)))

# ---------- history-based model, Theorem 2 ----------
S, i1, i2_, J1, J2, Q1, Q2 = sp.symbols("S i1 i2 J1 J2 Q1 Q2", nonnegative=True)
w3, a12, a21 = sp.symbols("w3 a12 a21", nonnegative=True)
Z1, Z2 = i1+J1, i2_+J2
Pp = 1-S-Z1-Z2-Q1-Q2
k = a12/(g1+m+w1)
al = 1-k*g1
E2R = (g1+m)/b1 + a12*(1-(g1+m)/b1)*g1/(g1+m+w1)               # E_2/R0_2
for name, toQ1, loss in (("single", w2*Pp, w1+w2), ("reset", 0, w3)):
    dQ1 = g1*i1 - b2*a12*Z2*Q1 - (w1+m)*Q1 + toQ1
    dJ2 = b2*a12*Z2*Q1 - (g2+m)*J2
    dP = g1*J1 + g2*J2 - (loss+m)*Pp
    dW = S+a12*Q1-(g2+m)/b2 - al*(S+a21*Q2-(g1+m)/b1) + k*(dQ1+dJ2+dP)
    v = w1 if name == "single" else w3
    claim = E2R-(g2+m)/b2 - al*a21*Q2 - k*(g1*(i2_+Q2)+(g1+m)*J2+(g1+m+v)*Pp)
    print(f"history, {name}: W' - claim =", sp.simplify(dW-claim))
print("history: E1*E2 at a12=a21=0:", sp.simplify((E2R*b2/(g2+m)).subs(a12, 0)*(b1/(g1+m)*(g2+m)/b2)))

# ---------- the same function works for the last-infection model of Johnston, Pell, Rubel (their eq. 9) ----------
eps = sp.symbols("eps", nonnegative=True)
u1, u2, V1, V2 = sp.symbols("u1 u2 V1 V2", nonnegative=True)
s0 = 1-u1-u2-V1-V2
kk = 1/(g1+w1)
dV1 = g1*u1 - w1*V1 - b2*V1*u2
dW = s0+V1-g2/b2 - (1-kk*g1)*(s0+(1-eps)*V2-g1/b1) + kk*dV1
cl = g1/b1+(1-g1/b1)*g1/(g1+w1)-g2/b2 - (1-kk*g1)*(1-eps)*V2 - kk*(g1*(u2+V2)+b2*V1*u2)
print("Johnston et al. (strain 2 cannot invade): W' - claim =", sp.simplify(dW-cl))
kk = (1-eps)/(g2+w2)
dV2 = g2*u2 - w2*V2 - b1*(1-eps)*V2*u1
dW = s0+(1-eps)*V2-g1/b1 - (1-kk*g2)*(s0+V1-g2/b2) + kk*dV2
cl = g2/b2+(1-eps)*(1-g2/b2)*g2/(g2+w2)-g1/b1 - (1-kk*g2)*V1 - kk*(g2*(u1+V1)+b1*(1-eps)*V2*u1)
print("Johnston et al. (strain 1 cannot invade): W' - claim =", sp.simplify(dW-cl))

# ---------- corollary 3 at commit 1465418: Q = R2 + J1 + P on the face without strain 2 ----------
W = b1*a21*(i1+J1)*Q2
Ps = sp.symbols("P", nonnegative=True)
for name, gain, loss, l in (("single", w1*Ps, w1+w2, w2), ("reset", 0, w3, w3)):
    dQ = (-W-(w2+m)*Q2+gain) + (W-(g1+m)*J1) + (g1*J1-(loss+m)*Ps)
    print(f"history, {name}: Q' + mQ + w2 R2 + l P =", sp.expand(dQ+m*(Q2+J1+Ps)+w2*Q2+l*Ps))
