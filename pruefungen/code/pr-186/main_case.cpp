// The headline case: L = 4.8 d, D = 10 y, R0 = 1.3, eps = 0.05, plus Katriel 2013 as positive control.
#include "season.hpp"
int main() {
    Par p{1.3, 365 / 4.8, 0.1, 0.05};
    std::mt19937_64 r(918273);
    int N = 1000; std::vector<double> u(N), x(N); std::vector<Res> o(N);
    for (int i = 0; i < N; i++) start(r, u[i], x[i], i < 500 ? -12 : -40);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < N; i++) o[i] = settle(p, u[i], x[i], 6000);
    for (int h = 0; h < 2; h++) {
        std::map<int, int> c; std::map<int, Res> e;
        for (int i = 500 * h; i < 500 * h + 500; i++) { c[o[i].k]++; e[o[i].k] = o[i]; }
        printf("starts with infected from 1e%d:\n", h ? -40 : -12);
        for (auto& q : c) { Res& z = e[q.first];
            printf("  period %d: %d of 500, mean %.4f %%, peak %.4f %%, trough %.6f %%, multiplier over the period %.4f\n",
                   q.first, q.second, 100 * z.mean, 100 * z.top, 100 * std::exp(z.low), z.m); }
    }
    printf("accuracy: cycle points with tolerance 1e-10 and 1e-13\n");
    for (int k : {1, 5}) for (auto& z : o) if (z.k == k) {
        Cycle a = newton(p, z.u, z.x, k); TOL() = 1e-13; Cycle b = newton(p, z.u, z.x, k); TOL() = 1e-10;
        printf("  period %d: difference in log y %.1e, in x %.1e, multipliers %.6f %.6f\n", k, fabs(a.u - b.u), fabs(a.x - b.x), a.m, b.m);
        break; }
    // range of eps with a stable 5-year rhythm
    for (auto& z : o) if (z.k == 5) {
        for (double f : {0.998, 1.002}) { double U = z.u, X = z.x, e = 0.05, last = e; 
            for (int i = 0; i < 2000; i++) { Par q = p; q.eps = e * f; if (q.eps > 1) break; Cycle c = newton(q, U, X, 5, 0.3); if (!c.ok || c.m >= 1) break; e = q.eps; U = c.u; X = c.x; last = e; }
            printf("5-year rhythm stable %s eps = %.4f\n", f < 1 ? "down to" : "up to", last); }
        break; }
    printf("Katriel 2013: SIR, 2 weeks, births 4 %%, b = 20 g\n");
    for (double e : {0.1, 0.21, 0.3, 0.45, 0.6, 0.7, 0.75, 0.8, 0.9}) {
        double g = 365. / 14, mu = 0.04; Par q{20 * g / (g + mu), g, 0, e, 0, mu};
        std::vector<Res> w(16); std::vector<double> a(16), b(16); for (int i = 0; i < 16; i++) start(r, a[i], b[i], -8);
        a[0] = std::log(mu * (1 / (g + mu) - 1 / (20 * g))); b[0] = (g + mu) / (20 * g);
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < 16; i++) w[i] = settle(q, a[i], b[i], 6000);
        std::map<int, int> c; for (auto& z : w) c[z.k]++;
        printf("  eps %.2f:", e); for (auto& z : c) printf(" period %d x%d", z.first, z.second);
        printf("  Lyapunov %.3f", lyapunov(q, w[0].u, w[0].x, 2000));
        // distance from the attractor at the time of the published plot (1500 years, equilibrium start)
        printf("\n"); }
}
