// The report's own parameter sets with T0 < 1.75 where the long-term outcome depends on the start: 32 starts, 12000 years.
#include "season.hpp"
int main() {
    double q[][4] = {{3.30, 6.428, 2.449, .1}, {4.63, 8.715, 3.473, .1}, {4.63, 8.715, 3.473, .3}, {4.17, 3.693, 1.810, .1}, {4.24, 1.710, 1.280, .1}, {5.22, 11.747, 3.442, .1}, {8.02, 12.488, 5.328, .3}, {4.09, 1.593, 2.207, .3}, {3.49, 3.522, 2.226, .1},
        {4.8, 3.5, 2, .05}, {4.8, 5, 2, .03}, {4.8, 10, 3, .03}, {4.8, 5, 3, .08}};
    printf("last four: the influenza rows of the disease table (weak season)\n");
    std::mt19937_64 r(2024);
    for (auto& w : q) { Par p{w[2], 365 / w[0], 1 / w[1], w[3]}; std::vector<double> u(32), x(32), l(32, NAN); std::vector<Res> o(32); for (int i = 0; i < 32; i++) start(r, u[i], x[i]);
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < 32; i++) { o[i] = settle(p, u[i], x[i], 12000); if (!o[i].k) l[i] = lyapunov(p, o[i].u, o[i].x, 3000); }
        std::map<int, int> k; std::map<int, double> m; double a = 9, b = -9; for (int i = 0; i < 32; i++) { k[o[i].k]++; if (o[i].k) m[o[i].k] = o[i].m; else { a = std::min(a, l[i]); b = std::max(b, l[i]); } }
        printf("L %.2f D %.3f R0 %.3f T0 %.2f eps %.2f:", w[0], w[1], w[2], T0(w[0], w[1], w[2]), w[3]);
        for (auto& z : k) if (z.first) printf(" period %d x%d (multiplier %.3f)", z.first, z.second, m[z.first]); else printf(" none x%d (Lyapunov %.3f to %.3f)", z.second, a, b);
        printf("\n"); fflush(stdout); }
}
