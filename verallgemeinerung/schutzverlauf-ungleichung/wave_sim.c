/* Simulation of the reduced problem (floating point, no proof).
 *
 *   F = R * (k * j),  j = s F,  s' = -j + (returns),  mass of j per period 2 is 1 at equilibrium.
 *
 * Protection time as in SATZ.md: an odd number of time units plus triangular jitter (width w), or,
 * with probability delta = 1/(1+Aw), an exponential time with rate pi.  The odd part is a mixture of
 * geometric laws: draw u uniform on [0,A]; at each odd time protection ends with probability
 * sech(u)^2.  Classes with u > 22 (chance < 1e-18 per period) are frozen at their initial profile.
 * Infectiousness: Gaussian lag 2+shift with standard deviation sigma, cut at 5 sigma.
 *
 * usage: wave_sim R Aw w sigma N periods shift floor
 *   N steps per time unit, floor = evenly spread share of the initial infections
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv)
{
    if (argc != 9) return 1;
    const double R = atof(argv[1]), Aw = atof(argv[2]), w = atof(argv[3]), eps = 5 * atof(argv[4]);
    const int N = atoi(argv[5]), G = atoi(argv[6]), P = 2 * N;
    const double shift = atof(argv[7]), fl = atof(argv[8]), dt = 1.0 / N;
    const double A = Aw / w, d = 1 / (1 + Aw), U = A < 22 ? A : 22;
    const int C = (int)ceil(4 * U);
    double *h = malloc(C * sizeof *h), *p = malloc(C * sizeof *p);
    for (int i = 0; i < C; i++) {
        double u = (i + 0.5) * U / C;
        h[i] = 1 / pow(cosh(u), 2);
        p[i] = (1 - d) * (U / A) / C;
    }
    const double frozen = (1 - d) * (1 - U / A);

    const int m = (int)(2 * eps * N), k0 = (int)round((2 + shift - eps) * N);
    double *k = malloc((m + 1) * sizeof *k), ks = 0;
    for (int j = 0; j <= m; j++) {
        double x = ((j + 0.5) / (m + 1) * 2 - 1) * 5;
        ks += k[j] = exp(-x * x / 2);
    }
    for (int j = 0; j <= m; j++) k[j] /= ks;

    const int q = (int)(w * N);
    double *tri = malloc((2 * q + 1) * sizeof *tri), ts = 0;
    for (int j = -q; j <= q; j++) ts += tri[j + q] = q + 1 - abs(j);
    for (int j = 0; j <= 2 * q; j++) tri[j] /= ts;

    const long T = (long)G * P, H = 3 * P;
    double *J = calloc(H + T, sizeof *J), *r = calloc(H + T + P, sizeof *r);
    double *W = calloc((long)C * P, sizeof *W), *r0 = calloc(P, sizeof *r0);
    const int wd = (int)(eps * N / 2) + 1;
    for (int i = 0; i < wd; i++) r0[i] = 1.0 / wd;
    for (int i = 0; i < P; i++) r0[i] = (1 - fl) * r0[i] + fl / P;
    for (long i = 0; i < H; i++) J[i] = r0[i % P];
    for (int f = 0; f < P; f++)
        for (int a = 0; a < C; a++) W[(long)f * C + a] = p[a] * r0[f] / h[a] * (1 - h[a]);
    for (long i = 0; i < H + N; i++) r[i] = (1 - d) * r0[(i + N) % P];

    double E = d / (1 - exp(-2 * M_PI)), s = exp(-R);
    const double loss = -expm1(-M_PI * dt);
    for (long i = H; i < H + T; i++) {
        double F = 0, ret = 0;
        for (int j = 0; j <= m; j++) F += k[j] * J[i - k0 - j];
        for (int j = -q; j <= q; j++) ret += tri[j + q] * r[i - j];
        ret += E * loss;
        E -= E * loss;
        s += ret;
        const double nj = -s * expm1(-R * F);
        s -= nj;
        J[i] = nj;
        E += d * nj;
        double *w1 = W + (long)(i % P) * C, rr = frozen * r0[i % P];
        for (int a = 0; a < C; a++) {
            w1[a] += p[a] * nj;
            const double x = h[a] * w1[a];
            rr += x;
            w1[a] -= x;
        }
        r[i + N] = rr;
        if ((i + 1) % P == 0) {
            const long g = (i + 1 - H) / P;
            if (g % (G / 6) == 0) {
                double mx = 0, sum = 0, mn = 1e300;
                for (long l = i + 1 - P; l <= i; l++) {
                    sum += J[l];
                    if (J[l] > mx) mx = J[l];
                    if (J[l] < mn) mn = J[l];
                }
                printf("  period %5ld  infections %.4f  max/mean %7.2f  min/mean %.2e\n", g, sum, mx * P / sum, mn * P / sum);
            }
        }
    }
    return 0;
}
