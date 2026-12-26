"""Second, separately written check: upper bound for Psi by monotone step sums in interval arithmetic (mpmath.iv).
F increases, so the mean of ln(s+F) over a cell is at most ln(s+F(right end)).  No quadrature formula is used."""
from mpmath import iv
iv.dps = 25


def upper(A, wn, wd, sn, sd, N):
    A, w, s = iv.mpf(A), iv.mpf(wn)/wd, iv.mpf(sn)/sd
    spread = A*w/(1+A*w); expo = 1/(1+A*w); norm = 1-iv.exp(-2*iv.pi); prod = iv.mpf(1); tot = iv.mpf(0); lo = iv.mpf(0)
    for i in range(1, N+1):
        t = iv.mpf(2*i)/N; u = t-1
        if 2*i <= N:                                   # left half of the triangle: area ((w+u)+)^2/(2w^2)
            h = w+u; tri = h*h/(2*w*w) if h.a > 0 else iv.mpf([0, (h.b*h.b/(2*w*w)).b if h.b > 0 else 0])
        else:
            h = w-u; tri = 1-h*h/(2*w*w) if h.a > 0 else iv.mpf(1)
        tot += iv.log(s+spread*tri+expo*(1-iv.exp(-iv.pi*t))/norm)
    return tot/N+iv.log(iv.log(1+1/s))


if __name__ == '__main__':
    for a in [(10, 3, 10, 1, 10, 4000), (60, 9, 25, 9, 100, 20000), (100, 1, 3, 1, 25, 20000), (1000, 1, 5, 1, 500, 20000)]:
        r = upper(*a); print(f'A={a[0]} w={a[1]}/{a[2]} s={a[3]}/{a[4]}  Psi <= {float(r.b):.6f}  certified negative: {r.b < 0}')
