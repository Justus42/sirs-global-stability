// Headline case (L 4.8, D 10, R0 1.3): which season strengths have a second outcome, and how small a push ends the 5-year rhythm.
#include "season.hpp"
int main() {
    std::mt19937_64 r(12); std::uniform_real_distribution<double> U(-1, 1);
    std::vector<double> u(96), x(96); for (int i = 0; i < 96; i++) start(r, u[i], x[i]);
    printf("eps: period x starts (96), up to 20000 years, 0 = none up to 48\n");
    for (double e : {.03, .04, .044, .046, .048, .05, .055, .06, .065, .067, .068, .069, .07, .072, .075, .08, .09, .1, .12, .14, .15, .16, .17, .18, .2}) { std::vector<int> k(96);
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < 96; i++) k[i] = settle(Par{1.3, 365 / 4.8, .1, e}, u[i], x[i], 20000).k;
        std::map<int, int> m; for (int i : k) m[i]++; printf("  %.3f:", e); for (auto& z : m) printf(" %dx%d", z.first, z.second); printf("\n"); }
    Par p{1.3, 365 / 4.8, .1, .05}; Res z; do { double a, b; start(r, a, b); z = settle(p, a, b, 3000); } while (z.k != 5);
    printf("one push at new year in a random year of the 5-year rhythm: infected changed by a random factor up to (1 +- a), susceptible unchanged; 200 pushes\n");
    for (double a : {.02, .05, .1, .2, .5}) { int c = 0; std::vector<double> f(200); std::vector<int> y(200); for (int i = 0; i < 200; i++) { f[i] = 1 + a * U(r); y[i] = i % 5; }
        #pragma omp parallel for schedule(dynamic) reduction(+ : c)
        for (int i = 0; i < 200; i++) { double s[2] = {z.u, z.x}; flow<2>(p, s, y[i]); c += settle(p, s[0] + std::log(f[i]), s[1], 3000).k == 5; }
        printf("  a = %.2f: still 5-year in %d of 200\n", a, c); }
}
