"""The hand estimates of SATZ.md, section 4 and Lemma 4, with z3.  Units Gamma = 1.  Same conventions as z3_claims.py.
The rates enter only through b0 = sqrt(1-kappa), m, delta, nu (w = sqrt(nu)); alpha, gamma > 0 exist iff m >= (1+b0)^2."""
import sys
from z3 import Real, Reals, Solver, Q, And, Or, Not
C = {}
def claim(f): C[f.__name__] = f; return f
def base():
    b0, m, de, nu = Reals('b0 m delta nu')
    B = b0 * b0; ka = 1 - B; f = m - B; S = f + 1
    return b0, B, ka, m, f, S, de, nu, [b0 > 0, b0 <= 1, m >= (1 + b0) ** 2, de > 0]
def CN(B, f, S, m, de, nu):     # (1+delta) c1 and N, C = (1+delta) c1/N
    return (nu - 1) * (B * (1 + de) - f * f) + B * (1 + de) * (S + de), m * (nu - 1) + (nu + de) * (1 - B + de)
@claim
def C_le_1_plus_x0():
    b0, B, ka, m, f, S, de, nu, h = base(); c, N = CN(B, f, S, m, de, nu)
    return h + [nu >= 1, Not(And(N > 0, c * de <= N * (de + S)))]
@claim
def C_gt_185_gives_nu_le_3_2():
    b0, B, ka, m, f, S, de, nu, h = base(); c, N = CN(B, f, S, m, de, nu)
    return h + [nu >= 1, 100 * c > 185 * N, Not(2 * nu <= 3)]
@claim
def control_C_gt_185_gives_nu_le_12():
    b0, B, ka, m, f, S, de, nu, h = base(); c, N = CN(B, f, S, m, de, nu)
    return h + [nu >= 1, 100 * c > 185 * N, Not(10 * nu <= 12)]
@claim
def nu_gt_4Sigma_C_gt_1_gives_delta_gt_10Sigma():
    b0, B, ka, m, f, S, de, nu, h = base(); c, N = CN(B, f, S, m, de, nu)
    return h + [nu > 4 * S, c > N, Not(de > 10 * S)]
def corner():
    b0, B, ka, m, f, S, de, nu, h = base(); w = Real('w')
    return b0, B, ka, m, f, S, de, w * w, w, h + [w > 1, w * w > 4 * S,
        w * w * (B * (1 + de) - f * f) > (1 + de) * (m * (2 * w - 1) + ka * (S + de))]
# the corner, one step of the text at a time (each step uses only what the step before gave)
@claim
def E1_delta_gt_8():
    b0, B, ka, m, f, S, de, nu, h = base(); return h + [(1 + de) * B > f * f, Not(de > 8)]
@claim
def E2_root_nu():              # nu B > m (2w - 1), w > 1  =>  w B > 1.866 m, and then nu > 55
    b0, B, ka, m, f, S, de, nu, h = base(); w = Real('w')
    return h + [w > 1, w * w * B > m * (2 * w - 1), Not(And(1000 * w * B > 1866 * m, w * w > 55))]
@claim
def E3():                      # m/f^2 + B/(3.48 m) <= 1
    b0, B, ka, m, f, S, de, nu, h = base(); return h + [Not(100 * B * f * f <= 348 * m * (f * f - m))]
@claim
def E4():                      # C <= 1 + m B/delta with delta > 53 f/B: below 1.03
    b0, B, ka, m, f, S, de, nu, h = base(); return h + [de * B > 53 * f, Not(100 * m * B < 3 * de)]
@claim
def E4_C_bound():              # C <= 1 + m B/delta for nu >= 1, b1 >= 0
    b0, B, ka, m, f, S, de, nu, h = base(); c, N = CN(B, f, S, m, de, nu)
    return h + [nu >= 1, B * (1 + de) >= (nu - 1) * f, Not(c * de <= N * (de + m * B))]
@claim
def lemma1_step():             # k^2 eps^2 + (1-eps)^2 X1 q^2 >= C X1 k q eps (1-eps) for C^2 X1 <= 4   (all letters free)
    k, ep, X1, q, Cc = Reals('k eps X1 q C')
    return [k > 0, ep > 0, ep < 1, X1 > 0, q > 0, Cc >= 0, Cc * Cc * X1 <= 4,
            Not(k * k * ep * ep + (1 - ep) ** 2 * X1 * q * q >= Cc * X1 * k * q * ep * (1 - ep))]
@claim
def lemma4_half():             # d <= 1/2 at nu = kappa: delta B D1^2 <= (3/2) (kappa+delta) (D1^2 - m(1+delta))
    b0, B, ka, m, f, S, de, nu, h = base(); D = S + de
    return h + [Not(2 * de * B * D * D <= 3 * (ka + de) * (D * D - m * (1 + de)))]
# Lemma 3, the steps that are more than one line
@claim
def L3_A_e_gt_1_gt_v():        # discriminant in case A; chi = kappa/r, a* = 1/r, N = eta P <= 0.4 (1-kappa)
    e, v, ka, r, N = Reals('e v kappa r N')
    return [r > 1, ka >= 0, ka < 1, e > 1, v > 0, v < 1, N > 0, 5 * N <= 2 * (1 - ka), e + (r - 1) * v < r, ka * e + (r - ka) * v >= r,
            Not((r + ka * e) ** 2 < 4 * e * r * r - N * ka * ka * e * e * v)]
@claim
def L3_B_loss():               # u om + 0.64 om^2/rho >= -0.391 u^2 for 0 < u <= 0.4
    u, rho = Reals('u rho'); om = rho - 1
    return [u > 0, 5 * u <= 2, rho > 0, Not(u * om * rho + Q(64, 100) * om * om >= -Q(391, 1000) * u * u * rho)]
@claim
def L3_D_t_ge_07():            # v1 > v0 impossible for t >= 0.7
    w, e = Reals('w e'); return [w > 0, w < 1, e > 0, e <= 1, Not(e * e < (1 + Q(7, 4) * w) ** 2 * (1 - w + e * w * w))]
@claim
def L3_D_t_lt_07():            # minimum over all v:  2 sqrt(1-w+e w^2) - 2 + w - t w (1-e) + 22 (1-t)^2 w^2 > 0 when 1-w+e w^2 < e^2
    w, e, t, q = Reals('w e t q')
    return [w > 0, w < 1, e > 0, e < 1, t >= 0, 10 * t < 7, q > 0, q * q == 1 - w + e * w * w, q < e,
            Not(2 * q - 2 + w - t * w * (1 - e) + 22 * (1 - t) ** 2 * w * w > 0)]
@claim
def control_L3_D_v0_too_small():  # control
    w, e = Reals('w e'); return [w > 0, w < 1, e > 0, e <= 1, Not(e * e < (1 + Q(1, 4) * w) ** 2 * (1 - w + e * w * w))]
def psi0():
    T, y, tau, b = Reals('T y tau b'); X, K = T - y, T + (T - 2) * y
    return T, y, tau, b, X, K, 4 * X * (1 + y) - 1, K + (1 - b) * (2 * y - b), [T > 1, y >= 0, X >= 1, 13 * tau >= 10 * T, tau * (4 * T + 7) >= 4 * T * T]
@claim
def six_right_end():           # b = 1/2
    T, y, tau, b, X, K, J, K2, h = psi0(); return h + [Not((1 + tau) * J > X * (2 * K + 2 * y - Q(1, 2)))]
@claim
def six_left_end():            # b = -P, 0 < P <= 1.3
    T, y, tau, b, X, K, J, K2, h = psi0(); P = Real('P'); return h + [P > 0, 10 * P <= 13, Not((1 + tau) * J * (1 + P) > X * (K + (2 * y + P) * (1 + P)))]
@claim
def seven_T_le_3():
    T, y, tau, b, X, K, J, K2, h = psi0(); return h + [T <= 3, b * (2 * tau + 1) >= tau, b < 1, Not(J > X * K2)]
@claim
def seven_T_3_4():
    T, y, tau, b, X, K, J, K2, h = psi0(); return h + [T > 3, T <= 4, b * (2 * tau + 1) >= tau, b < 1, Not(118 * J > 100 * X * K2)]
@claim
def seven_T_gt_4_b_1():        # b = 1
    T, y, tau, b, X, K, J, K2, h = psi0(); return h + [T > 4, Not((1 + tau) ** 2 * J > 4 * tau * X * K)]
@claim
def seven_T_gt_4_reduce():     # K (tau - 1) >= (1 + tau) b (2y - b)
    T, y, tau, b, X, K, J, K2, h = psi0(); return h + [T > 4, b >= 0, b <= 1, Not(K * (tau - 1) >= (1 + tau) * b * (2 * y - b))]
@claim
def control_seven_without_P1():
    T, y, tau, b, X, K, J, K2, h = psi0(); return h[:3] + [T > 4, 2 * tau >= T, Not((1 + tau) ** 2 * J > 4 * tau * X * K)]
if __name__ == '__main__':
    if sys.argv[1] == 'list': print(' '.join(C)); sys.exit()
    s = Solver(); s.set('timeout', int(sys.argv[2]) * 1000); s.add(*C[sys.argv[1]]()); r = str(s.check())
    print(f"{sys.argv[1]:44s} " + {'unsat': 'PROVED (unsat)', 'sat': 'counterexample'}.get(r, 'undecided (timeout)') + ('  [control, must be sat]' if 'control' in sys.argv[1] else ''))
