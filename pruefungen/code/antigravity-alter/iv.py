"""Minimal rigorous interval arithmetic using Python stdlib Decimal.

Every arithmetic operation uses explicit ROUND_FLOOR for lower bounds and
ROUND_CEILING for upper bounds with high working precision (default 80 digits).
Exponential exp_iv(x) uses argument reduction x = 2^k * t with |t| <= 1/2 and
a truncated Taylor series plus a rigorous remainder bound.
"""

from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
import math

PREC = 80


def _floor_op(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return fn()


def _ceil_op(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return fn()


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if isinstance(lo, IV):
            self.lo, self.hi = lo.lo, lo.hi
            return
        if hi is None:
            if isinstance(lo, (int, Decimal)):
                d = Decimal(lo)
                self.lo = d
                self.hi = d
            elif isinstance(lo, str):
                d = Decimal(lo)
                self.lo = d
                self.hi = d
            else:
                raise TypeError(f"Use str/int/Decimal/IV, got {type(lo)}")
        else:
            self.lo = Decimal(lo) if not isinstance(lo, Decimal) else lo
            self.hi = Decimal(hi) if not isinstance(hi, Decimal) else hi
        if self.lo > self.hi:
            raise ValueError(f"Empty interval: [{self.lo}, {self.hi}]")

    @staticmethod
    def rat(num, den):
        n = Decimal(num)
        d = Decimal(den)
        if d < 0:
            n, d = -n, -d
        return IV(_floor_op(lambda: n / d), _ceil_op(lambda: n / d))

    def __repr__(self):
        return f"[{float(self.lo):.15g}, {float(self.hi):.15g}]"

    def fmt(self, digits=12):
        # Format conservatively rounded outward
        with localcontext() as ctx:
            ctx.prec = PREC
            q = Decimal(10) ** (-digits)
            lo_s = self.lo.quantize(q, rounding=ROUND_FLOOR)
            hi_s = self.hi.quantize(q, rounding=ROUND_CEILING)
        return f"[{lo_s}, {hi_s}]"

    def width(self):
        return _ceil_op(lambda: self.hi - self.lo)

    def mid(self):
        with localcontext() as ctx:
            ctx.prec = PREC
            m = (self.lo + self.hi) / Decimal(2)
        return IV(m, m)

    def _coerce(self, other):
        if isinstance(other, IV):
            return other
        return IV(other)

    def __add__(self, other):
        o = self._coerce(other)
        return IV(_floor_op(lambda: self.lo + o.lo), _ceil_op(lambda: self.hi + o.hi))

    def __radd__(self, other):
        return self._coerce(other) + self

    def __neg__(self):
        return IV(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        o = self._coerce(other)
        return IV(_floor_op(lambda: self.lo - o.hi), _ceil_op(lambda: self.hi - o.lo))

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __mul__(self, other):
        o = self._coerce(other)
        prods_lo = [
            _floor_op(lambda: self.lo * o.lo),
            _floor_op(lambda: self.lo * o.hi),
            _floor_op(lambda: self.hi * o.lo),
            _floor_op(lambda: self.hi * o.hi),
        ]
        prods_hi = [
            _ceil_op(lambda: self.lo * o.lo),
            _ceil_op(lambda: self.lo * o.hi),
            _ceil_op(lambda: self.hi * o.lo),
            _ceil_op(lambda: self.hi * o.hi),
        ]
        return IV(min(prods_lo), max(prods_hi))

    def __rmul__(self, other):
        return self._coerce(other) * self

    def __truediv__(self, other):
        o = self._coerce(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing zero: {o}")
        return self * IV(_floor_op(lambda: Decimal(1) / o.hi), _ceil_op(lambda: Decimal(1) / o.lo))

    def __rtruediv__(self, other):
        return self._coerce(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("Only non-negative integer powers supported")
        if n == 0:
            return IV(1)
        if n == 1:
            return IV(self.lo, self.hi)
        if n % 2 == 0:
            if self.lo >= 0:
                return IV(_floor_op(lambda: self.lo ** n), _ceil_op(lambda: self.hi ** n))
            elif self.hi <= 0:
                return IV(_floor_op(lambda: self.hi ** n), _ceil_op(lambda: self.lo ** n))
            else:
                m = max(self.lo.copy_negate(), self.hi)
                return IV(Decimal(0), _ceil_op(lambda: m ** n))
        else:
            return IV(_floor_op(lambda: self.lo ** n), _ceil_op(lambda: self.hi ** n))

    def abs(self):
        if self.lo >= 0:
            return IV(self.lo, self.hi)
        if self.hi <= 0:
            return IV(self.hi.copy_negate(), self.lo.copy_negate())
        return IV(Decimal(0), max(self.lo.copy_negate(), self.hi))

    def exp(self):
        # exp is strictly increasing
        return IV(_exp_point(self.lo).lo, _exp_point(self.hi).hi)

    def cos(self):
        # Only used for rigorous small/general arguments via range reduction
        return _cos_iv(self)

    def sin(self):
        return _sin_iv(self)

    def __lt__(self, other):
        o = self._coerce(other)
        return self.hi < o.lo

    def __gt__(self, other):
        o = self._coerce(other)
        return self.lo > o.hi


def _exp_point(x: Decimal) -> IV:
    """Rigorous enclosure of exp(x) for exact Decimal x."""
    if x == 0:
        return IV(Decimal(1), Decimal(1))
    k = 0
    t = x
    # Reduce |t| <= 0.5 using exact division by 2 (only adds at most 1 ulp; keep as interval)
    ti = IV(x, x)
    half = IV(Decimal("0.5"), Decimal("0.5"))
    while max(ti.lo.copy_abs(), ti.hi.copy_abs()) > Decimal("0.5"):
        ti = ti * half
        k += 1
    # Taylor series up to order N (for |t| <= 0.5, 45 terms gives error < 1e-69)
    N = 50
    s = IV(1, 1)
    term = IV(1, 1)
    for n in range(1, N + 1):
        term = term * ti / IV(n, n)
        s = s + term
    # Rigorous remainder bound for |t| <= r <= 0.5:
    # |sum_{n>N} t^n / n!| <= r^(N+1) / (N+1)! * (1 / (1 - r/(N+2))) <= 2 * r^(N+1) / (N+1)!
    r = _ceil_op(lambda: max(ti.lo.copy_abs(), ti.hi.copy_abs()))
    assert r <= Decimal("0.51")
    num = _ceil_op(lambda: Decimal(2) * (r ** (N + 1)))
    den = Decimal(math.factorial(N + 1))
    rem = _ceil_op(lambda: num / den)
    res = s + IV(rem.copy_negate(), rem)
    # Square k times
    for _ in range(k):
        # exp > 0 so clamp lower bound >= 0 if tiny
        if res.lo < 0:
            res = IV(Decimal(0), res.hi)
        res = res * res
    return res


def exp_iv(x):
    if not isinstance(x, IV):
        x = IV(x)
    return x.exp()


def _pi_iv() -> IV:
    """Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)."""
    def atan_inv_int(m: int) -> IV:
        inv_m = IV(1) / IV(m)
        inv_m2 = inv_m * inv_m
        s = IV(0)
        p = inv_m
        # Alternating series: error after N terms bounded by next term magnitude
        for k in range(50):
            t = p / IV(2 * k + 1)
            s = s + (t if k % 2 == 0 else -t)
            p = p * inv_m2
        rem = _ceil_op(lambda: p.hi / Decimal(2 * 50 + 1))
        return s + IV(rem.copy_negate(), rem)
    return IV(4) * (IV(4) * atan_inv_int(5) - atan_inv_int(239))


PI_IV = _pi_iv()


def _trig_small(t: IV, is_cos: bool) -> IV:
    """Rigorous cos(t) or sin(t) for |t| <= 1 using alternating Taylor series."""
    r = max(t.lo.copy_abs(), t.hi.copy_abs())
    assert r <= Decimal("1.1"), f"|t| too large: {r}"
    # Expand in power series around 0 with remainder bound r^M / M!
    N = 35
    if is_cos:
        s = IV(0)
        p = IV(1)
        t2 = t * t
        for k in range(N):
            term = p / IV(math.factorial(2 * k))
            s = s + (term if k % 2 == 0 else -term)
            p = p * t2
        rem = _ceil_op(lambda: (r ** (2 * N)) / Decimal(math.factorial(2 * N)))
        res = s + IV(rem.copy_negate(), rem)
    else:
        s = IV(0)
        p = t
        t2 = t * t
        for k in range(N):
            term = p / IV(math.factorial(2 * k + 1))
            s = s + (term if k % 2 == 0 else -term)
            p = p * t2
        rem = _ceil_op(lambda: (r ** (2 * N + 1)) / Decimal(math.factorial(2 * N + 1)))
        res = s + IV(rem.copy_negate(), rem)
    return IV(max(Decimal(-1), res.lo), min(Decimal(1), res.hi))


def _cos_point(x: Decimal) -> IV:
    # Reduce modulo 2*pi, then use angle-halving if needed
    two_pi = IV(2) * PI_IV
    with localcontext() as ctx:
        ctx.prec = PREC
        m = int((IV(x) / two_pi).mid().lo.to_integral_value())
    t = IV(x) - IV(m) * two_pi
    k = 0
    half = IV(Decimal("0.5"))
    while max(t.lo.copy_abs(), t.hi.copy_abs()) > Decimal("0.8"):
        t = t * half
        k += 1
    c = _trig_small(t, is_cos=True)
    for _ in range(k):
        c = IV(2) * c * c - IV(1)
        c = IV(max(Decimal(-1), c.lo), min(Decimal(1), c.hi))
    return c


def _sin_point(x: Decimal) -> IV:
    two_pi = IV(2) * PI_IV
    with localcontext() as ctx:
        ctx.prec = PREC
        m = int((IV(x) / two_pi).mid().lo.to_integral_value())
    t = IV(x) - IV(m) * two_pi
    k = 0
    half = IV(Decimal("0.5"))
    while max(t.lo.copy_abs(), t.hi.copy_abs()) > Decimal("0.8"):
        t = t * half
        k += 1
    s = _trig_small(t, is_cos=False)
    c = _trig_small(t, is_cos=True)
    for _ in range(k):
        s_new = IV(2) * s * c
        c_new = IV(2) * c * c - IV(1)
        s = IV(max(Decimal(-1), s_new.lo), min(Decimal(1), s_new.hi))
        c = IV(max(Decimal(-1), c_new.lo), min(Decimal(1), c_new.hi))
    return s


def _cos_iv(x: IV) -> IV:
    # Conservative: if width is tiny, sample endpoints + check critical points
    if x.width() == 0:
        return _cos_point(x.lo)
    # Check if interval contains any multiple of pi
    two_pi = IV(2) * PI_IV
    k_lo = math.floor(float(x.lo / PI_IV.lo)) - 1
    k_hi = math.ceil(float(x.hi / PI_IV.lo)) + 1
    vals = [_cos_point(x.lo), _cos_point(x.hi)]
    for k in range(k_lo, k_hi + 1):
        pt = IV(k) * PI_IV
        if pt.lo <= x.hi and pt.hi >= x.lo:
            vals.append(IV(1 if k % 2 == 0 else -1))
    return IV(min(v.lo for v in vals), max(v.hi for v in vals))


def _sin_iv(x: IV) -> IV:
    return _cos_iv(x - PI_IV / IV(2))


def union_iv(ivs):
    return IV(min(v.lo for v in ivs), max(v.hi for v in ivs))


def check_exp_sanity():
    # Self-test: exp(0)=1, exp(1)~2.718281828459045235360..., exp(1)*exp(-1)=1, sin^2+cos^2=1
    e1 = exp_iv(1)
    assert e1.lo > Decimal("2.71828182845904523536") and e1.hi < Decimal("2.71828182845904523537")
    em1 = exp_iv(-1)
    prod = e1 * em1
    assert prod.lo <= 1 <= prod.hi and prod.width() < Decimal("1e-60")
    s = _sin_point(Decimal("1.23456789"))
    c = _cos_point(Decimal("1.23456789"))
    sc = s * s + c * c
    assert sc.lo <= 1 <= sc.hi and sc.width() < Decimal("1e-50")
    return f"OK: exp(1)={e1.fmt(20)}, exp(1)*exp(-1) width={float(prod.width()):.2e}, sin^2+cos^2 width={float(sc.width()):.2e}"


if __name__ == "__main__":
    print(check_exp_sanity())
