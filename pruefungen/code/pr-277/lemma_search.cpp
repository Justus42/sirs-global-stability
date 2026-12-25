// Adversarial search against Lemma 1 (|j| <= i when g <= 2w), several cities with moving, own design (floating point).
// All events are instantaneous limits: infection pulses (size z_k, sign sigma_k in each city), mixing of the city
// populations by a nonnegative matrix (limit of fast moving, the same for S, I, R), then waiting with per-city g_k = c_k w_k.
// Pulses and mixing are limits of bounded rates, so a violation here would give one for bounded rates.
// D = i - j and E = i + j are propagated directly, without cancellation.   Usage: lemma_search c K sick seconds seed
#include <cmath>
#include <time.h>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef long double R;
const int P = 5;                                 // rounds
int K, NP;                                       // cities, parameters per round
double cmax_; int sick;
struct V { R s, D, E, rm, rp; };                 // D = i - j, E = i + j, rm = r - rho, rp = r + rho
static double cl(double x, double a, double b) { return x < a ? a : x > b ? b : x; }
double value(const vector<double>& x) {
    V v[4]; double best = 1e9; const double* q = x.data();
    for (int k = 0; k < K; k++) v[k] = {expl(cl(*q++, -8, 8)), 0, 0, 0, 0};
    for (int p = 0; p < P; p++) {
        for (int k = 0; k < K; k++) {            // pulse: s -> s e^-z ; p = j + rho moves to e^-z (p + sigma z s)
            R z = expl(cl(q[0], -9, 5)), sg = tanhl(2 * q[1]); q += 2;
            R e = expl(-z), m = -expm1l(-z), pp = ((v[k].E - v[k].D) + (v[k].rp - v[k].rm)) / 2, s = v[k].s;
            // di = s m ;  dj = -p m + sigma z e s
            v[k].D += s * m + pp * m - sg * z * e * s;
            v[k].E += s * m - pp * m + sg * z * e * s;
            v[k].s = s * e;
        }
        for (int k = 0; k < K; k++) { R i = (v[k].D + v[k].E) / 2; if (i > 1e-14L) best = fmin(best, (double)(fminl(v[k].D, v[k].E) / i)); }
        V u[4]; for (int k = 0; k < K; k++) u[k] = {0, 0, 0, 0, 0};
        for (int l = 0; l < K; l++) {            // moving: share from l to k
            double wgt[4], sum = 0, wi[4], si = 0;
            for (int k = 0; k < K; k++) { wgt[k] = k == l ? 1 : exp(cl(q[k], -12, 8)); sum += wgt[k]; wi[k] = k == l ? 1 : exp(cl(q[K + k], -12, 8)); si += wi[k]; }
            for (int k = 0; k < K; k++) { R f = wgt[k] / sum, fi = sick ? wi[k] / si : f;
                u[k].s += f * v[l].s; u[k].D += fi * v[l].D; u[k].E += fi * v[l].E; u[k].rm += f * v[l].rm; u[k].rp += f * v[l].rp; }
            q += 2 * K;
        }
        for (int k = 0; k < K; k++) {            // waiting: w-time tw, g-time tg = c_k tw
            R tw = expl(cl(q[0], -9, 4)), c = cmax_ * (q[1] > 0 ? 1.0 : exp(q[1])); q += 2;
            R eg = expl(-c * tw), ew = expl(-tw), h = fabsl(c - 1) < 1e-9L ? tw * ew : c * (ew - eg) / (c - 1), keep = 1 - eg - h;
            u[k].s += keep * (u[k].D + u[k].E) / 2 + (1 - ew) * (u[k].rm + u[k].rp) / 2;
            u[k].rm = u[k].rm * ew + u[k].D * h; u[k].rp = u[k].rp * ew + u[k].E * h; u[k].D *= eg; u[k].E *= eg; v[k] = u[k];
        }
        // after moving the ratio can only be worse in the sick-moves-differently control; before the next pulse:
        for (int k = 0; k < K; k++) { R i = (v[k].D + v[k].E) / 2; if (i > 1e-14L) best = fmin(best, (double)(fminl(v[k].D, v[k].E) / i)); }
    }
    return best;
}
int main(int n, char** a) {
    cmax_ = atof(a[1]); K = atoi(a[2]); sick = atoi(a[3]); double secs = atof(a[4]); mt19937_64 g(atoi(a[5]));
    normal_distribution<double> N(0, 1); uniform_real_distribution<double> U(0, 1);
    int dim = K + P * (2 * K + 2 * K * K + 2 * K); double all = 1e9; long evals = 0, starts = 0;
    timespec t0, t1; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t0);
    for (;;) {
        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t1); if (t1.tv_sec - t0.tv_sec > secs) break;
        vector<double> x(dim), y; for (auto& q : x) q = 1.7 * N(g);
        double f = value(x), sz = 1; starts++;
        for (int it = 0; it < 30000; it++) {
            y = x; double u = U(g);
            if (u < 0.3) for (auto& q : y) q += sz * 0.3 * N(g); else { int r = u < 0.7 ? 1 : 3; while (r--) y[g() % dim] += 2 * sz * N(g); }
            double fy = value(y); evals++;
            if (fy < f) { x = y; f = fy; sz = fmin(sz * 1.4, 3); } else sz = fmax(sz * 0.985, 1e-6);
        }
        all = fmin(all, f);
    }
    printf("g <= %.2f w  cities %d  sick move %s  starts %4ld  evaluations %.1e   min (i-|j|)/i = %+.3e\n", cmax_, K, sick ? "differently" : "alike", starts, (double)evals, all);
}
