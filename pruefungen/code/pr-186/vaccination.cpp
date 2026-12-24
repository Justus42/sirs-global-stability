// The vaccination tables: share s of the eradicating rate nu = s d (R0 - 1); 48 starts.
#include "season.hpp"
int main() {
    struct C { const char* n; double L, D, R; } cs[] = {{"seasonal CoV", 7, 1, 2}, {"Covid", 7, 1.5, 5}, {"Covid", 7, 0.75, 3}, {"influenza", 4.8, 5, 2}};
    int M = 48; std::mt19937_64 r(5150); std::vector<double> u(M), x(M); for (int i = 0; i < M; i++) start(r, u[i], x[i]);
    for (auto& c : cs) { printf("%s L=%g D=%g R0=%g\n", c.n, c.L, c.D, c.R);
        for (double s : {0., 0.2, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9}) { double g = 365 / c.L, d = 1 / c.D, nu = s * d * (c.R - 1);
            printf("  share %.1f T0 %.2f", s, 2 * M_PI / std::sqrt(g * (d * (c.R - 1) - nu)));
            for (double e : {0.1, 0.2, 0.35, 0.5}) { std::vector<Res> o(M);
                #pragma omp parallel for schedule(dynamic)
                for (int i = 0; i < M; i++) o[i] = settle(Par{c.R, g, d, e, nu}, u[i], x[i], 4000);
                std::map<int, std::pair<int, Res>> k; for (auto& z : o) { auto& q = k[z.k]; q.first++; q.second = z; }
                printf(" | eps %.2f:", e); for (auto& z : k) printf(" per %d x%d mean %.3f%% peak %.2f%%", z.first, z.second.first, 100 * z.second.second.mean, 100 * z.second.second.top); }
            printf("\n"); fflush(stdout); } }
}
