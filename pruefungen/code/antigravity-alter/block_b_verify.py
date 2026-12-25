"""Independent rigorous verification of Block B:
verallgemeinerung/altersstruktur-lange-immunitaet/BEWEIS.md (Satz 3 & Hilfssatz)

Uses our own Decimal interval arithmetic (iv.py) extended to complex intervals (CIV)
and rigorous matrix exponentials via truncated Taylor series + explicit norm remainder.
Certifies a zero z* of the characteristic function F(z) with Re(z*) > 0 for M10, M5, M2
using the Krawczyk / Banach contraction theorem on a closed disk in C.
"""

from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
import math
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv import IV, exp_iv, _ceil_op, _floor_op, PREC


def sqrt_iv_hi(x: Decimal) -> Decimal:
    """Upper bound on sqrt(x) for x >= 0."""
    if x == 0:
        return Decimal(0)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return x.sqrt()


def sqrt_iv_lo(x: Decimal) -> Decimal:
    """Lower bound on sqrt(x) for x >= 0."""
    if x == 0:
        return Decimal(0)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return x.sqrt()


def sqrt_iv(a: IV) -> IV:
    assert a.lo >= 0
    return IV(sqrt_iv_lo(a.lo), sqrt_iv_hi(a.hi))


class CIV:
    """Rectangular complex interval re + i*im."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = re if isinstance(re, IV) else IV(re)
        self.im = im if isinstance(im, IV) else IV(im)

    def __repr__(self):
        return f"({self.re.fmt(12)} + {self.im.fmt(12)}i)"

    def __add__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(self.re + o.re, self.im + o.im)

    def __radd__(self, o):
        return CIV(o) + self

    def __neg__(self):
        return CIV(-self.re, -self.im)

    def __sub__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return CIV(o) - self

    def __mul__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def __rmul__(self, o):
        return CIV(o) * self

    def __truediv__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        denom = o.re * o.re + o.im * o.im
        if denom.lo <= 0:
            raise ZeroDivisionError(f"Complex division by interval containing 0: {o}")
        return CIV(
            (self.re * o.re + self.im * o.im) / denom,
            (self.im * o.re - self.re * o.im) / denom,
        )

    def abs_hi(self) -> Decimal:
        """Rigorous upper bound on max |z| for z in self."""
        a = max(self.re.lo.copy_abs(), self.re.hi.copy_abs())
        b = max(self.im.lo.copy_abs(), self.im.hi.copy_abs())
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            return (a * a + b * b).sqrt()

    def abs_iv(self) -> IV:
        # Upper bound
        hi = self.abs_hi()
        # Lower bound
        re_min = Decimal(0) if (self.re.lo <= 0 <= self.re.hi) else min(self.re.lo.copy_abs(), self.re.hi.copy_abs())
        im_min = Decimal(0) if (self.im.lo <= 0 <= self.im.hi) else min(self.im.lo.copy_abs(), self.im.hi.copy_abs())
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = (re_min * re_min + im_min * im_min).sqrt()
        return IV(lo, hi)

    def norm1_hi(self) -> Decimal:
        return _ceil_op(lambda: max(self.re.lo.copy_abs(), self.re.hi.copy_abs()) + max(self.im.lo.copy_abs(), self.im.hi.copy_abs()))


def mat_mul_r(A, B):
    n = len(A)
    C = [[IV(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = IV(0)
            for k in range(n):
                if (A[i][k].lo != 0 or A[i][k].hi != 0) and (B[k][j].lo != 0 or B[k][j].hi != 0):
                    s = s + A[i][k] * B[k][j]
            C[i][j] = s
    return C


def mat_vec_r(A, v):
    n = len(A)
    out = []
    for i in range(n):
        s = IV(0)
        for k in range(n):
            s = s + A[i][k] * v[k]
        out.append(s)
    return out


def mat_inf_norm_r(A) -> Decimal:
    """Upper bound on operator infinity-norm ||A||_inf = max_i sum_j |A_ij|."""
    mx = Decimal(0)
    for row in A:
        s = Decimal(0)
        for e in row:
            ehi = max(e.lo.copy_abs(), e.hi.copy_abs())
            s = _ceil_op(lambda: s + ehi)
        if s > mx:
            mx = s
    return mx


def mat_exp_r(A, N=50):
    """Rigorous real interval matrix exponential via scaling & squaring + Taylor remainder.
    Uses submultiplicative infinity norm: ||sum_{n>N} B^n/n!||_inf <= 2 * r^(N+1)/(N+1)! for r <= N/2.
    """
    n = len(A)
    normA = mat_inf_norm_r(A)
    k = 0
    scale = Decimal(1)
    while _ceil_op(lambda: normA / scale) > Decimal("0.5"):
        k += 1
        scale *= Decimal(2)
    inv_scale = IV(1) / IV(scale)
    B = [[A[i][j] * inv_scale for j in range(n)] for i in range(n)]
    r = mat_inf_norm_r(B)
    # Sum_{m=0}^N B^m / m!
    S = [[IV(1 if i == j else 0) for j in range(n)] for i in range(n)]
    P = [[IV(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for m in range(1, N + 1):
        P = mat_mul_r(P, B)
        inv_m = IV.rat(1, m)
        P = [[P[i][j] * inv_m for j in range(n)] for i in range(n)]
        S = [[S[i][j] + P[i][j] for j in range(n)] for i in range(n)]
    rem = _ceil_op(lambda: (Decimal(2) * (r ** (N + 1))) / Decimal(math.factorial(N + 1)))
    rem_iv = IV(rem.copy_negate(), rem)
    S = [[S[i][j] + rem_iv for j in range(n)] for i in range(n)]
    for _ in range(k):
        S = mat_mul_r(S, S)
    return S


def mat_mul_c(A, B):
    n = len(A)
    C = [[CIV(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = CIV(0)
            for k in range(n):
                if (A[i][k].re.lo != 0 or A[i][k].re.hi != 0 or A[i][k].im.lo != 0 or A[i][k].im.hi != 0) and \
                   (B[k][j].re.lo != 0 or B[k][j].re.hi != 0 or B[k][j].im.lo != 0 or B[k][j].im.hi != 0):
                    s = s + A[i][k] * B[k][j]
            C[i][j] = s
    return C


def mat_vec_c(A, v):
    n = len(A)
    out = []
    for i in range(n):
        s = CIV(0)
        for k in range(n):
            s = s + A[i][k] * v[k]
        out.append(s)
    return out


def mat_inf_norm_c(A) -> Decimal:
    mx = Decimal(0)
    for row in A:
        s = Decimal(0)
        for e in row:
            ehi = e.abs_hi()
            s = _ceil_op(lambda: s + ehi)
        if s > mx:
            mx = s
    return mx


def mat_exp_c(A, N=50):
    """Rigorous complex interval matrix exponential via scaling & squaring."""
    n = len(A)
    normA = mat_inf_norm_c(A)
    k = 0
    scale = Decimal(1)
    while _ceil_op(lambda: normA / scale) > Decimal("0.5"):
        k += 1
        scale *= Decimal(2)
    inv_scale = IV(1) / IV(scale)
    B = [[CIV(A[i][j].re * inv_scale, A[i][j].im * inv_scale) for j in range(n)] for i in range(n)]
    r = mat_inf_norm_c(B)
    S = [[CIV(1 if i == j else 0) for j in range(n)] for i in range(n)]
    P = [[CIV(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for m in range(1, N + 1):
        P = mat_mul_c(P, B)
        inv_m = IV.rat(1, m)
        P = [[CIV(P[i][j].re * inv_m, P[i][j].im * inv_m) for j in range(n)] for i in range(n)]
        S = [[S[i][j] + P[i][j] for j in range(n)] for i in range(n)]
    rem = _ceil_op(lambda: (Decimal(2) * (r ** (N + 1))) / Decimal(math.factorial(N + 1)))
    rem_civ = CIV(IV(rem.copy_negate(), rem), IV(rem.copy_negate(), rem))
    # Each entry of the remainder matrix has |err| <= rem, so Re, Im in [-rem, rem]
    S = [[S[i][j] + rem_civ for j in range(n)] for i in range(n)]
    for _ in range(k):
        S = mat_mul_c(S, S)
    return S


def compute_steady_and_R0(stages, g, w, J_star):
    """stages: list of (L, b, H). Returns (int_Hi, c, R0, stage_data)."""
    # Augmented 4x4 state v = (s, i, 1, int_i)
    # v' = [ -(lam+w), -w, w, 0; lam, -g, 0, 0; 0,0,0,0; 0,1,0,0 ] v
    v = [IV(1), IV(0), IV(1), IV(0)]
    int_Hi = IV(0)
    # Also compute R0/c = int_0^omega H(a) int_0^a e^{-g(a-tau)} b(tau) dtau da
    # For single-stage state (i0, 1, int_i0): i0' = -g*i0 + b, int_i0' = i0
    vr = [IV(0), IV(1), IV(0)]
    R0_over_c = IV(0)

    stage_data = []
    for L, b, H in stages:
        lam = J_star * b
        M = [
            [-(lam + w), -w, w, IV(0)],
            [lam, -g, IV(0), IV(0)],
            [IV(0), IV(0), IV(0), IV(0)],
            [IV(0), IV(1), IV(0), IV(0)],
        ]
        # Reset integral accumulator for this stage
        vs = [v[0], v[1], IV(1), IV(0)]
        ML = [[M[i][j] * L for j in range(4)] for i in range(4)]
        E = mat_exp_r(ML)
        v_next = mat_vec_r(E, vs)
        # Note: store end-of-stage (s, i) and Matrix E_3x3? Actually we need s(a) along the stage!
        # Better: for the perturbation ODE, couple (s, i, 1, x, y, int_y) in a single 6x6 matrix!
        int_Hi = int_Hi + H * v_next[3]

        # R0 accumulator
        Mr = [
            [-g, b, IV(0)],
            [IV(0), IV(0), IV(0)],
            [IV(1), IV(0), IV(0)],
        ]
        vrs = [vr[0], IV(1), IV(0)]
        MrL = [[Mr[i][j] * L for j in range(3)] for i in range(3)]
        Er = mat_exp_r(MrL)
        vr_next = mat_vec_r(Er, vrs)
        R0_over_c = R0_over_c + H * vr_next[2]

        stage_data.append((L, b, H, v[0], v[1]))
        v = [v_next[0], v_next[1], IV(1), IV(0)]
        vr = [vr_next[0], IV(1), IV(0)]

    c = J_star / int_Hi
    R0 = c * R0_over_c
    return int_Hi, c, R0


def eval_F_and_Fp(stages, g, w, J_star, int_Hi, z: CIV):
    """Evaluate F(z) = int_0^omega H(a) y(a; z) da - int_0^omega H(a) i*(a) da
    and F'(z) = int_0^omega H(a) dy/dz(a; z) da, where perturbation is scaled by dJ = J*.

    Coupled linear ODE on each stage with constant (lam, g, w, b):
      s'  = -(lam+w) s - w i + w * 1
      i'  =  lam s     - g i
      1'  =  0
      x'  = -(lam+w+z) x - w y - lam * s       (since dJ = J*, dJ*b = lam)
      y'  =  lam x     - (g+z) y + lam * s
      Ix' =  ... wait: for d/dz:
      x_z' = -(lam+w+z) x_z - w y_z - x
      y_z' =  lam x_z     - (g+z) y_z - y
      Iy'  =  y
      Iyz' =  y_z

    Total state dimension = 9 (s, i, 1, x, y, x_z, y_z, Iy, Iyz).
    Wait: since we only need exact scaling, notice we integrate stage by stage
    and accumulate H * Iy and H * Iyz!
    """
    # State: [s, i, 1, x, y, x_z, y_z, Iy, Iyz]
    state = [CIV(1), CIV(0), CIV(1), CIV(0), CIV(0), CIV(0), CIV(0), CIV(0), CIV(0)]
    sum_Hy = CIV(0)
    sum_Hyz = CIV(0)
    for L, b, H in stages:
        lam = CIV(J_star * b)
        gw = CIV(g)
        ww = CIV(w)
        # Matrix M * L (9x9)
        M = [[CIV(0) for _ in range(9)] for _ in range(9)]
        # s'
        M[0][0] = -(lam + ww)
        M[0][1] = -ww
        M[0][2] = ww
        # i'
        M[1][0] = lam
        M[1][1] = -gw
        # 1' = 0
        # x'
        M[3][0] = -lam
        M[3][3] = -(lam + ww + z)
        M[3][4] = -ww
        # y'
        M[4][0] = lam
        M[4][3] = lam
        M[4][4] = -(gw + z)
        # x_z'
        M[5][3] = -CIV(1)
        M[5][5] = -(lam + ww + z)
        M[5][6] = -ww
        # y_z'
        M[6][4] = -CIV(1)
        M[6][5] = lam
        M[6][6] = -(gw + z)
        # Iy' = y
        M[7][4] = CIV(1)
        # Iyz' = y_z
        M[8][6] = CIV(1)

        # Multiply by L
        Lc = CIV(L)
        ML = [[M[r][c] * Lc for c in range(9)] for r in range(9)]
        # Zero accumulators for this stage
        st_in = list(state)
        st_in[7] = CIV(0)
        st_in[8] = CIV(0)
        E = mat_exp_c(ML, N=50)
        st_out = mat_vec_c(E, st_in)
        Hc = CIV(H)
        sum_Hy = sum_Hy + Hc * st_out[7]
        sum_Hyz = sum_Hyz + Hc * st_out[8]
        state = st_out
        state[7] = CIV(0)
        state[8] = CIV(0)

    F = sum_Hy - CIV(int_Hi)
    Fp = sum_Hyz
    return F, Fp


def eval_F_only(stages, g, w, J_star, int_Hi, z: CIV):
    """Faster 6x6 evaluation for Newton float/initial refinement if needed."""
    state = [CIV(1), CIV(0), CIV(1), CIV(0), CIV(0), CIV(0)]
    sum_Hy = CIV(0)
    for L, b, H in stages:
        lam = CIV(J_star * b)
        gw = CIV(g)
        ww = CIV(w)
        M = [[CIV(0) for _ in range(6)] for _ in range(6)]
        M[0][0] = -(lam + ww); M[0][1] = -ww; M[0][2] = ww
        M[1][0] = lam; M[1][1] = -gw
        M[3][0] = -lam; M[3][3] = -(lam + ww + z); M[3][4] = -ww
        M[4][0] = lam; M[4][3] = lam; M[4][4] = -(gw + z)
        M[5][4] = CIV(1)
        Lc = CIV(L)
        ML = [[M[r][c] * Lc for c in range(6)] for r in range(6)]
        st_in = list(state); st_in[5] = CIV(0)
        st_out = mat_vec_c(mat_exp_c(ML, N=50), st_in)
        sum_Hy = sum_Hy + CIV(H) * st_out[5]
        state = st_out; state[5] = CIV(0)
    return sum_Hy - CIV(int_Hi)


def certify_root(name, stages, g, w, J_star, int_Hi, z0_re: str, z0_im: str, r_str: str):
    """Rigorous Krawczyk / Banach contraction certification on square/disk around z0."""
    # First refine z0 using 2 Newton steps in high precision (midpoint only, non-rigorous hint)
    z0 = CIV(IV(z0_re), IV(z0_im))
    for _ in range(3):
        f0, fp0 = eval_F_and_Fp(stages, g, w, J_star, int_Hi, z0)
        step = f0 / fp0
        z0 = CIV(step.re.mid() * IV(-1) + z0.re.mid(), step.im.mid() * IV(-1) + z0.im.mid())

    r = Decimal(r_str)
    # Center point enclosure
    F0, Fp0 = eval_F_and_Fp(stages, g, w, J_star, int_Hi, z0)
    # Disk enclosed in square D = z0 + [-r, r] + i[-r, r]
    D = CIV(z0.re + IV(r.copy_negate(), r), z0.im + IV(r.copy_negate(), r))
    _, FpD = eval_F_and_Fp(stages, g, w, J_star, int_Hi, D)

    # Krawczyk operator on complex disk {z: |z - z0| <= r} (subset of D):
    # |T(z) - z0| <= |F(z0)/Fp(z0)| + |1 - Fp(D)/Fp(z0)| * r
    newton_step = (F0 / Fp0).abs_hi()
    lip_mat = CIV(1) - (FpD / Fp0)
    lip = lip_mat.abs_hi()
    r_new = _ceil_op(lambda: newton_step + lip * r)
    re_min = _floor_op(lambda: z0.re.lo - r)
    print(f"  [{name}] z0 = ({z0.re.fmt(12)}) + ({z0.im.fmt(12)})i")
    print(f"  [{name}] r = {r:.2e}, |F(z0)/F'(z0)| <= {float(newton_step):.3e}, lip <= {float(lip):.3e}, r_new <= {float(r_new):.3e}")
    print(f"  [{name}] F(z0) width: re={float(F0.re.width()):.2e}, im={float(F0.im.width()):.2e}")
    assert lip < Decimal(1), f"{name}: lip >= 1: {lip}"
    assert r_new < r, f"{name}: contraction failed: {r_new} >= {r}"
    assert re_min > Decimal(0), f"{name}: Re(z*) not strictly positive: {re_min}"
    enc = CIV(z0.re + IV(r.copy_negate(), r), z0.im + IV(r.copy_negate(), r))
    print(f"  [{name}] CERTIFIED unique root in disk: Re(z*) in [{float(enc.re.lo):.12f}, {float(enc.re.hi):.12f}] > 0, Im(z*) in [{float(enc.im.lo):.12f}, {float(enc.im.hi):.12f}]")
    return enc


def main():
    print("=== BLOCK B: RIGOROUS VERIFICATION OF SATZ 3 (M10, M5, M2) ===")
    g = IV(52)
    cases = [
        (
            "M10",
            [(IV(2), IV(4), IV(1)), (IV(2), IV(3), IV(4)), (IV(71), IV(1), IV(1))],
            IV.rat(1, 10),
            IV.rat(3, 100),
            "0.0597",
            "1.64",
            "1e-4",
            IV(4),  # a2
        ),
        (
            "M5",
            [(IV.rat(3, 2), IV(5), IV(1)), (IV.rat(3, 2), IV(3), IV(5)), (IV(72), IV(1), IV(1))],
            IV.rat(1, 5),
            IV.rat(1, 20),
            "0.0505",
            "2.14",
            "1e-4",
            IV(3),  # a2
        ),
        (
            "M2",
            [(IV(1), IV(15), IV(1)), (IV(1), IV(6), IV(15)), (IV(73), IV(1), IV(1))],
            IV.rat(1, 2),
            IV.rat(1, 25),
            "0.2501",
            "3.242",
            "1e-4",
            IV(2),  # a2
        ),
    ]

    for name, stages, w, J_star, zr0, zi0, r_str, a2 in cases:
        print(f"\n--- {name} ---")
        int_Hi, c, R0 = compute_steady_and_R0(stages, g, w, J_star)
        print(f"  int H i* = {int_Hi.fmt(15)}")
        print(f"  c        = {c.fmt(15)}")
        print(f"  R0       = {R0.fmt(15)}  > 1 ? {R0 > IV(1)}")
        assert R0 > IV(1)

        # Uniqueness bound check
        max_H = max(H for _, _, H in stages)
        max_b = max(b for _, b, _ in stages)
        J_ub = c * ((IV(1) + IV(75) * w) + (max_H - IV(1)) * (IV(1) + w * a2)) / g
        Jb_ub = J_ub * max_b
        thresh = (sqrt_iv(g) - sqrt_iv(w)) ** 2
        print(f"  J_ub * max(b) <= {Jb_ub.fmt(8)}  vs  (sqrt(g)-sqrt(w))^2 >= {thresh.fmt(8)}")
        assert Jb_ub < thresh
        assert thresh > IV(42)

        # Certify unstable eigenvalue
        certify_root(name, stages, g, w, J_star, int_Hi, zr0, zi0, r_str)

    print("\nALL BLOCK B RIGOROUS CHECKS PASSED.")


if __name__ == "__main__":
    main()
