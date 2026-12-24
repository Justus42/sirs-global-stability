// Independent check of PR 186.  One city, seasonal contact rate, time unit one year.
// State (u, x) = (log infected, susceptible); Dormand-Prince 5(4) with adaptive steps.
//   u' = b(t) x - (g+mu),  x' = (d+mu)(1-x) - d e^u - b(t) x e^u - nu x,
//   b(t) = R (g+mu)(1 + eps cos 2 pi t).
// A k-year rhythm is accepted only after Newton's method on the k-year map has converged,
// all multipliers are below 1, and the free-running trajectory is within 1e-3 of it.
#pragma once
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
struct Par { double R, g, d, eps, nu = 0, mu = 0; };
struct Stat { double top = -1e300, low = 1e300, sum = 0; };
inline double& TOL() { static double t = 1e-10; return t; }
template <int N>
inline void rhs(const Par& p, double t, const double* s, double* f) {
    double b = p.R * (p.g + p.mu) * (1 + p.eps * std::cos(2 * M_PI * t));
    double y = std::exp(s[0]), x = s[1];
    f[0] = b * x - p.g - p.mu;
    f[1] = (p.d + p.mu) * (1 - x) - p.d * y - b * x * y - p.nu * x;
    if (N > 2) {
        double c = -(p.d + b * x) * y, e = -(p.d + p.mu) - b * y - p.nu;
        f[2] = b * s[4]; f[3] = b * s[5];
        f[4] = c * s[2] + e * s[4]; f[5] = c * s[3] + e * s[5];
    }
}
// integrate `years` whole years starting at an integer time
template <int N>
void flow(const Par& p, double* s, int years, Stat* st = nullptr) {
    static const double A[7][6] = {{0}, {1. / 5}, {3. / 40, 9. / 40}, {44. / 45, -56. / 15, 32. / 9},
        {19372. / 6561, -25360. / 2187, 64448. / 6561, -212. / 729},
        {9017. / 3168, -355. / 33, 46732. / 5247, 49. / 176, -5103. / 18656},
        {35. / 384, 0, 500. / 1113, 125. / 192, -2187. / 6784, 11. / 84}};
    static const double C[7] = {0, 1. / 5, 3. / 10, 4. / 5, 8. / 9, 1, 1};
    static const double E[7] = {71. / 57600, 0, -71. / 16695, 71. / 1920, -17253. / 339200, 22. / 525, -1. / 40};
    double k[7][N], w[N];
    double h = 1e-4;
    for (int Y = 0; Y < years; Y++) {
        double t = 0;
        rhs<N>(p, t, s, k[0]);
        while (t < 1) {
            bool end = false;
            double hh = std::min(h, 0.02);
            if (t + hh >= 1 - 1e-13) { hh = 1 - t; end = true; }
            for (int i = 1; i < 7; i++) {
                for (int l = 0; l < N; l++) {
                    double q = 0;
                    for (int j = 0; j < i; j++) q += A[i][j] * k[j][l];
                    w[l] = s[l] + hh * q;
                }
                rhs<N>(p, t + C[i] * hh, w, k[i]);
            }
            double err = 0;
            for (int l = 0; l < N; l++) {
                double q = 0;
                for (int j = 0; j < 7; j++) q += E[j] * k[j][l];
                double sc = l < 2 ? 1.0 : std::max(1.0, std::fabs(s[l])) * 100;
                double v = std::fabs(hh * q) / (TOL() * sc);
                if (!(v < 1e300)) { err = INFINITY; break; }   // std::max alone would swallow NaN
                err = std::max(err, v);
            }
            if (!(err < 1e300)) { h = hh / 10; continue; }
            if (err <= 1) {
                if (st) {
                    double y = std::exp(w[0]);
                    st->top = std::max(st->top, y); st->low = std::min(st->low, w[0]);
                    st->sum += hh * (std::exp(s[0]) + y) / 2 - hh * hh / 12 * (y * k[6][0] - std::exp(s[0]) * k[0][0]);
                }
                for (int l = 0; l < N; l++) { s[l] = w[l]; k[0][l] = k[6][l]; }
                t = end ? 1 : t + hh;
            }
            double fac = 0.9 * std::pow(std::max(err, 1e-10), -0.2);
            if (!end || err > 1) h = hh * std::min(5.0, std::max(0.2, fac));
        }
    }
}
struct Cycle { bool ok = false; double u = 0, x = 0, m = 0; };
inline double mult(double a, double b, double c, double e) {
    double tr = a + e, de = a * e - b * c, q = tr * tr / 4 - de;
    return q < 0 ? std::sqrt(de) : std::fabs(tr) / 2 + std::sqrt(q);
}
inline Cycle newton(const Par& p, double u, double x, int k, double maxmove = 1) {
    Cycle r; double u0 = u, x0 = x;
    for (int it = 0; it < 25; it++) {
        double s[6] = {u, x, 1, 0, 0, 1};
        flow<6>(p, s, k);
        double a = s[2] - 1, b = s[3], c = s[4], e = s[5] - 1, D = a * e - b * c, r1 = s[0] - u, r2 = s[1] - x;
        double du = -(e * r1 - b * r2) / D, dx = -(a * r2 - c * r1) / D;
        double q = std::max(std::fabs(du) / 0.5, std::fabs(dx) / 0.1);
        if (!(q < 1e8)) return r;
        if (q > 1) { du /= q; dx /= q; }
        u += du; x += dx;
        if (std::fabs(u - u0) > maxmove || x <= 0 || x > 1 || std::fabs(x - x0) > maxmove) return r;
        if (std::fabs(du) + std::fabs(dx) < 1e-8) {
            r.ok = true; r.u = u; r.x = x; r.m = mult(s[2], s[3], s[4], s[5]); return r;
        }
    }
    return r;
}
struct Res { int k = 0; double u, x, top, low, mean, m; int years; };   // k = 0: nothing stable found
inline Res settle(const Par& p, double u, double x, int tmax, int K = 48) {
    std::vector<std::array<double, 2>> H;
    double s[2] = {u, x};
    int done = 0;
    double next = 100;
    while (done < tmax) {
        H.clear();
        for (int i = 0; i < 2 * K + 1; i++) { flow<2>(p, s, 1); H.push_back({s[0], s[1]}); done++; }
        if (done < next) continue;
        next = done * 1.3;
        int n = H.size();
        for (int k = 1; k <= K; k++) {
            double w = 0;
            for (int i = n - k; i < n; i++)
                w = std::max(w, std::max(std::fabs(H[i][0] - H[i - k][0]), 5 * std::fabs(H[i][1] - H[i - k][1])));
            if (w > 0.02) continue;
            Cycle c = newton(p, s[0], s[1], k, 0.1);
            if (!c.ok || c.m >= 1 || std::fabs(c.u - s[0]) > 1e-3) continue;
            int prime = k;
            for (int j = 1; j < k; j++) if (k % j == 0) {
                double q[2] = {c.u, c.x}; flow<2>(p, q, j);
                if (std::fabs(q[0] - c.u) + std::fabs(q[1] - c.x) < 1e-6) { prime = j; break; }
            }
            Res r; r.k = prime; r.m = c.m; r.u = c.u; r.x = c.x; r.years = done;
            Stat t; double q[2] = {c.u, c.x}; flow<2>(p, q, prime, &t);
            r.top = t.top; r.low = t.low; r.mean = t.sum / prime;
            return r;
        }
    }
    if (!(std::fabs(s[0]) < 1e300 && std::fabs(s[1]) < 1e300)) { std::fprintf(stderr, "run broke down\n"); std::exit(1); }
    Res r; r.k = 0; Stat t; double q[2] = {s[0], s[1]}; flow<2>(p, q, 200, &t);
    r.u = s[0]; r.x = s[1]; r.top = t.top; r.low = t.low; r.mean = t.sum / 200; r.m = NAN; r.years = done;
    return r;
}
inline double lyapunov(const Par& p, double u, double x, int years) {
    double v0 = 1, v1 = 0.3, L = 0, s0 = u, s1 = x;
    for (int i = 0; i < years; i++) {
        double s[6] = {s0, s1, 1, 0, 0, 1}; flow<6>(p, s, 1);
        double a = s[2] * v0 + s[3] * v1, b = s[4] * v0 + s[5] * v1, r = std::hypot(a, b);
        L += std::log(r); v0 = a / r; v1 = b / r; s0 = s[0]; s1 = s[1];
    }
    return L / years;
}
// start: infected log-uniform in [10^lo, 0.5], susceptible uniform in the rest
inline void start(std::mt19937_64& r, double& u, double& x, double lo = -12) {
    std::uniform_real_distribution<double> U(0, 1);
    double e = lo + U(r) * (std::log10(0.5) - lo);
    u = e * std::log(10.); x = 0.001 + 0.999 * U(r) * (1 - std::exp(u));
}
inline double T0(double L, double D, double R) { return 2 * M_PI * std::sqrt(L / 365 * D / (R - 1)); }
