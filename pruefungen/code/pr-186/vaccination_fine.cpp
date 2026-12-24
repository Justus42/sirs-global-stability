// Finer steps of the vaccination rate for the two table statements: seasonal CoV at eps 0.2, influenza at eps 0.1.  32 starts.
#include "season.hpp"
int main() {
    struct C { const char* n; double L, D, R, e; } cs[] = {{"seasonal CoV", 7, 1, 2, .2}, {"influenza", 4.8, 5, 2, .1}};
    for (auto& c : cs) for (int j = 0; j < 20; j++) { double s = j * .05, g = 365 / c.L, d = 1 / c.D, nu = s * d * (c.R - 1);
        std::mt19937_64 r(60 + j); std::vector<double> u(32), x(32); std::vector<Res> o(32); for (int i = 0; i < 32; i++) start(r, u[i], x[i]);
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < 32; i++) o[i] = settle(Par{c.R, g, d, c.e, nu}, u[i], x[i], 4000);
        std::map<int, std::pair<int, Res>> k; for (auto& z : o) { auto& q = k[z.k]; q.first++; q.second = z; }
        printf("%s eps %.1f share %.2f T0 %.2f:", c.n, c.e, s, 2 * M_PI / std::sqrt(g * (d * (c.R - 1) - nu)));
        for (auto& z : k) printf(" per %d x%d mean %.3f%% peak %.2f%% mult %.2f;", z.first, z.second.first, 100 * z.second.second.mean, 100 * z.second.second.top, z.second.second.m); printf("\n"); }
}
