// Smallest g/w (constant g = c, w = 1) at which |j| <= i is found violated within life span T.  One cohort, NP infection pulses.
// free = 0: sigma = 1 and only i - j < 0 counts (one city, separable contacts).  free = 1: any sigma (network, Theorem 3).
// Method: continuation. From a violation at c the same schedule is re-optimised while c is lowered.  Floating point (long double);
// the winning schedules are printed and re-checked in interval arithmetic by limits_check.py.   Usage: limits T free NP seconds seed
#include <cmath>
#include <time.h>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef long double R;
double T; int fr, NP; const double MARGIN = 1e-8;
double value(const vector<double>& x, R c) {            // x: NP log sizes, NP-1 log waits, NP sigma parameters
    R W = 0, s = 1, D = 0, E = 0, rm = 0, rp = 0; double best = 1e9;
    for (int k = 0; k + 1 < NP; k++) W += expl(x[NP + k]);
    for (int k = 0; k < NP; k++) {
        R z = expl(fmin(fmax(x[k], -12.), 6.)), sg = fr ? tanhl(3 * x[2 * NP - 1 + k]) : 1, e = expl(-z), m = -expm1l(-z);
        R p = ((E - D) + (rp - rm)) / 2;
        // s m (1 - sg) + sg s (1 - e^-z - z e^-z), written without cancellation for small z
        R q = z < 0.01L ? z * z / 2 - z * z * z / 3 + z * z * z * z / 8 - z * z * z * z * z / 30 : m - z * e;
        D += (1 - sg) * s * m + p * m + sg * s * q; E += (1 + sg) * s * m - p * m - sg * s * q; s *= e;
        R i = (D + E) / 2; if (k) best = fmin(best, (double)((fr ? fminl(D, E) : D) / i));
        if (k == NP - 1) break;
        R t = T * expl(x[NP + k]) / W, eg = expl(-c * t), ew = expl(-t), h = c * (ew - eg) / (c - 1);
        s += (1 - eg - h) * i + (1 - ew) * (rm + rp) / 2;
        rm = rm * ew + D * h; rp = rp * ew + E * h; D *= eg; E *= eg;
    }
    return best;
}
int main(int n, char** a) {
    T = atof(a[1]); fr = atoi(a[2]); NP = atoi(a[3]); double secs = atof(a[4]); mt19937_64 g(atoi(a[5]));
    normal_distribution<double> N(0, 1); uniform_real_distribution<double> U(0, 1);
    int dim = 3 * NP - 1; double cbest = 1e6; vector<double> xb; timespec t0, t1; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t0);
    auto el = [&] { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t1); return t1.tv_sec - t0.tv_sec + 1e-9 * (t1.tv_nsec - t0.tv_nsec); };
    int starts = 0;
    while (el() < secs) {
        vector<double> x(dim), y; for (auto& q : x) q = 1.5 * N(g);
        if (starts++ % 3 == 2 && xb.size()) { x = xb; for (auto& q : x) q += 0.4 * N(g); }
        double c = starts % 3 == 0 && xb.size() ? cbest * 1.05 : 60 + 20 / T, f = value(x, c), sz = 1; int idle = 0;
        while (idle < 12000 && el() < secs) {
            y = x; if (U(g) < 0.4) for (auto& q : y) q += sz * 0.4 * N(g); else y[g() % dim] += 2 * sz * N(g);
            double fy = value(y, c);
            if (fy < f) { x = y; f = fy; sz = fmin(sz * 1.4, 2); } else { sz = fmax(sz * 0.98, 1e-7); }
            if (f < -MARGIN) {                              // violated: lower c as far as the schedule allows
                double lo = 1, hi = c; for (int b = 0; b < 45; b++) { double m = (lo + hi) / 2; (value(x, m) < -MARGIN ? hi : lo) = m; }
                if (hi < c * (1 - 1e-7)) idle = 0;
                c = hi * (1 - 1e-6); f = value(x, c); if (hi < cbest) { cbest = hi; xb = x; } sz = fmax(sz, 1e-3);
            }
            idle++; if (idle % 3000 == 0) sz = 0.3;
        }
    }
    printf("%g %d %d %.5f %d", T, fr, NP, cbest, starts); R W = 0; for (int k = 0; k + 1 < NP; k++) W += expl(xb[NP + k]);
    for (int k = 0; k < NP; k++) printf(" %.12Lg", expl(fmin(fmax(xb[k], -12.), 6.)));
    for (int k = 0; k + 1 < NP; k++) printf(" %.12Lg", T * expl(xb[NP + k]) / W);
    for (int k = 0; k < NP; k++) printf(" %.6Lg", fr ? tanhl(3 * xb[2 * NP - 1 + k]) : 1.0L);
    puts("");
}
