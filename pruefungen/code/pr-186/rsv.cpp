// RSV-like rates over the R0 range that Weber et al. 2001 estimated with a SIRS model (1.2 to 2.1), and basin shares by start size.
#include "season.hpp"
int main() {
    std::vector<double> E; for (double e = 0.02; e < 1.001; e += 0.02) E.push_back(e);
    printf("smallest eps (steps 0.02, 8 starts) with a start that is not yearly, up to 1\n");
    for (double L : {4.5, 7.5, 10.}) for (double D : {0.5, 0.75, 1.}) { printf("L %4.1f D %.2f:", L, D);
        for (double R : {1.2, 1.5, 1.8, 2.1, 3.}) { std::mt19937_64 r(3); double u[8], x[8]; for (int i = 0; i < 8; i++) start(r, u[i], x[i]); double hit = -1; int per = 0;
            for (size_t b = 0; b < E.size() && hit < 0; b += 4) { int k[32] = {0}; for (int i = 0; i < 32; i++) k[i] = 1;
                #pragma omp parallel for schedule(dynamic)
                for (int i = 0; i < 32; i++) if (b + i / 8 < E.size()) k[i] = settle(Par{R, 365 / L, 1 / D, std::min(1., E[b + i / 8])}, u[i % 8], x[i % 8], 1200).k;
                for (int i = 0; i < 32; i++) if (k[i] != 1) { hit = E[b + i / 8]; per = k[i]; break; } }
            if (hit < 0) printf("  R0 %.1f T0 %.2f never", R, T0(L, D, R)); else printf("  R0 %.1f T0 %.2f %.2f (%d y)", R, T0(L, D, R), hit, per); }
        printf("\n"); fflush(stdout); }
    printf("headline case, share of starts in the 5-year rhythm by size of the start (400 each)\n");
    std::mt19937_64 r(99); std::uniform_real_distribution<double> U(0, 1);
    for (int h = -12; h < 0; h += 2) { int c = 0;
        std::vector<double> u(400), x(400); for (int i = 0; i < 400; i++) { u[i] = (h + 2 * U(r)) * std::log(10.); if (h == -2) u[i] = std::log(0.01 + 0.49 * U(r)); x[i] = U(r) * (1 - std::exp(u[i])); }
        #pragma omp parallel for schedule(dynamic) reduction(+ : c)
        for (int i = 0; i < 400; i++) c += settle(Par{1.3, 365 / 4.8, 0.1, 0.05}, u[i], x[i], 3000).k == 5;
        printf("  infected 1e%d to 1e%d: %d of 400\n", h, h + 2, c); }
}
