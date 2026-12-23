// Interval matrix kernel for wave_interval.py. All floating point operations that enter a bound run under FE_UPWARD.
// An interval [lo, hi] is stored as (n, h) with n = -lo, so that both ends are rounded up.
// usage: kernel DIR   (reads DIR/meta.txt, A.bin, sym.bin, ph.bin, lamcol.bin, res.bin, eta.bin; writes RA.bin, RB0.bin, RB.bin, RT.bin)
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;
typedef vector<double> V;
struct I { double n, h; };                                            // real interval [-n, h]
static inline I add(I a, I b) { return {a.n + b.n, a.h + b.h}; }
static inline I neg(I a) { return {a.h, a.n}; }
static inline I mul(I a, I b) {                                       // upper ends of -(xy) and xy over the four corners
    double al = -a.n, bl = -b.n;                                      // exact
    double h = max(max(al * bl, al * b.h), max(a.h * bl, a.h * b.h));
    double n = max(max(a.n * bl, a.n * b.h), max((-a.h) * bl, (-a.h) * b.h));
    return {n, h};
}
struct C { I r, i; };
static inline C cadd(C a, C b) { return {add(a.r, b.r), add(a.i, b.i)}; }
static inline C cmul(C a, C b) { return {add(mul(a.r, b.r), neg(mul(a.i, b.i))), add(mul(a.r, b.i), mul(a.i, b.r))}; }
static double cabsup(C a) { double x = max(fabs(a.r.n), fabs(a.r.h)), y = max(fabs(a.i.n), fabs(a.i.h)); return sqrt(x * x + y * y); }
static V rd(const string& f, size_t want) {
    FILE* p = fopen(f.c_str(), "rb"); if (!p) { perror(f.c_str()); exit(2); }
    V v(want); size_t g = fread(v.data(), 8, want, p); if (g != want) { fprintf(stderr, "short read %s\n", f.c_str()); exit(2); } fclose(p); return v;
}
static void wr(const string& f, const V& v) { FILE* p = fopen(f.c_str(), "wb"); fwrite(v.data(), 8, v.size(), p); fclose(p); }
static C getc_(const V& v, size_t k) { return {{v[4 * k], v[4 * k + 1]}, {v[4 * k + 2], v[4 * k + 3]}}; }   // file layout: -relo, rehi, -imlo, imhi
// out[j] += a0*b0[j] + ... with every operation rounded up
__attribute__((noinline)) static void axpy4(double* __restrict o, const double* a, const double* __restrict b0, const double* __restrict b1,
                                            const double* __restrict b2, const double* __restrict b3, int n) {
    double x0 = a[0], x1 = a[1], x2 = a[2], x3 = a[3];
    for (int j = 0; j < n; j++) o[j] = o[j] + x0 * b0[j] + x1 * b1[j] + x2 * b2[j] + x3 * b3[j];
}
int main(int argc, char** argv) {
    string d = string(argv[1]) + "/"; int K, H, n; FILE* m = fopen((d + "meta.txt").c_str(), "r"); if (fscanf(m, "%d %d %d", &K, &H, &n) != 3) return 2; fclose(m);
    const int D = 2 * K + 1, dim = 3 * D + 1, L = 2 * H + 1, NC = dim + 1;       // last column: residual
    V A = rd(d + "A.bin", 2 * (size_t)dim * dim), sy = rd(d + "sym.bin", 8 * 4 * (size_t)L), ph = rd(d + "ph.bin", 4 * (size_t)n);
    V lc = rd(d + "lamcol.bin", 4 * 3 * (size_t)L), rs = rd(d + "res.bin", 4 * (size_t)dim), et = rd(d + "eta.bin", 4 * (size_t)D), tp = rd(d + "twopi.bin", 2);
    // symbols: 0 aa0, 1 aaS, 2 aPS, 3 vaS, 4 vv0, 5 vPS, 6 Pv0, 7 PP0
    const int ro[8] = {0, 0, 0, 1, 1, 1, 2, 2}, co[8] = {0, 0, 2, 0, 1, 2, 1, 2}; const bool sh[8] = {0, 1, 1, 1, 0, 1, 0, 0};
    fesetround(FE_UPWARD); volatile double one = 1, tiny = 1e-30; if (!(one + tiny > 1)) return 3;
    // W as midpoint + radius (componentwise): entry in [mid - rad, mid + rad] for real and imaginary part
    size_t sz = (size_t)dim * NC; V Mr(sz), Mi(sz), Rad(sz);
    auto entry = [&](int i, int j) -> C {
        C z = {{0, 0}, {0, 0}};
        if (j == dim - 0) return getc_(rs, i);
        if (i == 0) { if (j >= 1 && j <= D) return getc_(et, j - 1); return z; }
        int b = (i - 1) / D, ki = (i - 1) % D - K;
        if (j == 0) { if (abs(ki) <= H) return getc_(lc, (size_t)b * L + ki + H); return z; }
        int c = (j - 1) / D, kj = (j - 1) % D - K, q = ki - kj;
        if (abs(q) <= H) for (int s = 0; s < 8; s++) if (ro[s] == b && co[s] == c) {
            C t = getc_(sy, (size_t)s * L + q + H); if (sh[s]) t = cmul(t, getc_(ph, ((kj % n) + n) % n)); z = cadd(z, t); }
        if (b == c && q == 0) { I k = {-(double)ki, (double)ki}, w = {tp[0], tp[1]}; z.i = add(z.i, mul(k, w)); }
        return z;
    };
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 16)
        for (int i = 0; i < dim; i++) for (int j = 0; j < NC; j++) {
            C z = entry(i, j); size_t p = (size_t)i * NC + j; double a = (z.r.h - z.r.n) / 2, b = (z.i.h - z.i.n) / 2; Mr[p] = a; Mi[p] = b;
            Rad[p] = max(max(z.r.h - a, z.r.n + a), max(z.i.h - b, z.i.n + b));
        }
    }
    V RA(4 * (size_t)dim), RB(4 * (size_t)NC); double maxrad = 0; for (double x : Rad) maxrad = max(maxrad, x); printf("largest entry radius of W: %.2e\n", maxrad);
    const int BK = 64; auto comp = [&](int i) { return i == 0 ? 0 : 1 + (i - 1) / D; };
    #pragma omp parallel
    {
        fesetround(FE_UPWARD); V ra(4 * (size_t)dim), rb(4 * (size_t)NC); const int BI = 32; V rh(BI * NC), rn(BI * NC), ih(BI * NC), in(BI * NC), rr(BI * NC);
        #pragma omp for schedule(dynamic, 1)
        for (int i0 = 0; i0 < dim; i0 += BI) {
            int ni = min(BI, dim - i0); for (V* v : {&rh, &rn, &ih, &in, &rr}) fill(v->begin(), v->end(), 0.);
            for (int k0 = 0; k0 < dim; k0 += BK) for (int c0 = 0; c0 < NC; c0 += 1024) {
                int nc = min(1024, NC - c0), k1 = min(dim, k0 + BK);
                for (int ii = 0; ii < ni; ii++) {
                    const double* a = &A[2 * (size_t)(i0 + ii) * dim]; size_t o = (size_t)ii * NC + c0;
                    for (int k = k0; k < k1; k += 4) {
                        double p[4] = {0}, q[4] = {0}, mp[4] = {0}, mq[4] = {0}, s[4] = {0}; const double *r[4], *y[4], *e[4];
                        for (int t = 0; t < 4; t++) { int kk = min(k + t, k1 - 1); if (k + t < k1) { p[t] = a[2 * kk]; q[t] = a[2 * kk + 1]; mp[t] = -p[t]; mq[t] = -q[t]; s[t] = fabs(p[t]) + fabs(q[t]); }
                            size_t z = (size_t)kk * NC + c0; r[t] = &Mr[z]; y[t] = &Mi[z]; e[t] = &Rad[z]; }
                        axpy4(&rh[o], p, r[0], r[1], r[2], r[3], nc);  axpy4(&rh[o], mq, y[0], y[1], y[2], y[3], nc);
                        axpy4(&rn[o], mp, r[0], r[1], r[2], r[3], nc); axpy4(&rn[o], q, y[0], y[1], y[2], y[3], nc);
                        axpy4(&ih[o], p, y[0], y[1], y[2], y[3], nc);  axpy4(&ih[o], q, r[0], r[1], r[2], r[3], nc);
                        axpy4(&in[o], mp, y[0], y[1], y[2], y[3], nc); axpy4(&in[o], mq, r[0], r[1], r[2], r[3], nc);
                        axpy4(&rr[o], s, e[0], e[1], e[2], e[3], nc);
                    }
                }
            }
            for (int ii = 0; ii < ni; ii++) {
                int i = i0 + ii, b = comp(i); const double* a = &A[2 * (size_t)i * dim];
                for (int k = 0; k < dim; k++) { double x = fabs(a[2 * k]), y = fabs(a[2 * k + 1]); ra[(size_t)b * dim + k] += sqrt(x * x + y * y); }
                for (int j = 0; j < NC; j++) { size_t o = (size_t)ii * NC + j; double h = rh[o], l = rn[o];       // [-l, h] contains Re (A mid)
                    if (i == j) { h += -1.0; l += 1.0; }
                    double x = max(fabs(h), fabs(l)) + rr[o], y = max(fabs(ih[o]), fabs(in[o])) + rr[o]; rb[(size_t)b * NC + j] += sqrt(x * x + y * y); }
            }
        }
        #pragma omp critical
        { for (size_t t = 0; t < RA.size(); t++) RA[t] += ra[t]; for (size_t t = 0; t < RB.size(); t++) RB[t] += rb[t]; }
    }
    wr(d + "RB0.bin", RB);                                                       // rows |i| <= K alone, for test_kernel.py
    // rows |i| > K of the block columns, and all rows of the columns K < |k| <= K + H, by the triangle inequality
    V as(8 * (size_t)L); for (size_t t = 0; t < as.size(); t++) as[t] = cabsup(getc_(sy, t));
    double tplo = -tp[0]; auto inv = [&](int i) { double den = -((-(double)abs(i)) * tplo); return 1.0 / den; };      // den rounded down, 1/den up
    for (int s = 0; s < 8; s++) for (int kj = -K; kj <= K; kj++) { double x = 0; for (int q = -H; q <= H; q++) if (abs(kj + q) > K) x += as[(size_t)s * L + q + H] * inv(kj + q);
        RB[(size_t)(1 + ro[s]) * NC + 1 + co[s] * D + kj + K] += x; }
    for (int b = 0; b < 3; b++) for (int i = -H; i <= H; i++) if (abs(i) > K) RB[(size_t)(1 + b) * NC] += cabsup(getc_(lc, (size_t)b * L + i + H)) * inv(i);
    V RT(4 * 3 * 2 * (size_t)H);                                                 // [component][column block][k], k = -(K+H)..-(K+1), K+1..K+H
    for (int s = 0; s < 8; s++) for (int t = 0; t < 2 * H; t++) { int kj = t < H ? -(K + H) + t : K + 1 + t - H; size_t at = (size_t)co[s] * 2 * H + t, N = 6 * (size_t)H;
        for (int q = -H; q <= H; q++) { int i = kj + q; double x = as[(size_t)s * L + q + H];
            if (abs(i) <= K) for (int r = 0; r < 4; r++) RT[r * N + at] += RA[(size_t)r * dim + 1 + ro[s] * D + i + K] * x; else RT[(1 + ro[s]) * N + at] += x * inv(i); } }
    wr(d + "RA.bin", RA); wr(d + "RB.bin", RB); wr(d + "RT.bin", RT); return 0;
}
