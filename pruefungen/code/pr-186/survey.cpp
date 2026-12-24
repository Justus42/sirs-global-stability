// usage: survey FILE...  Re-evaluates every parameter set of the report's survey files with own starts,
// then a fresh random sample (same distributions, new seed).  Counts sets with a start that is not yearly.
#include "season.hpp"
#include <cstring>
struct Row { double L, D, R; int w[4]; };
int main(int c, char** v) {
    std::vector<Row> q; char b[400];
    for (int i = 1; i < c; i++) { FILE* f = fopen(v[i], "r"); while (fgets(b, 400, f)) if (b[0] != '#') { Row r; double t; sscanf(b, "%lf %lf %lf %lf %d %d %d %d", &r.L, &r.D, &r.R, &t, r.w, r.w + 1, r.w + 2, r.w + 3); q.push_back(r); } }
    int own = q.size(); std::mt19937_64 r(424242); std::uniform_real_distribution<double> U(0, 1);
    int NEW = 200; for (int i = 0; i < NEW; i++) q.push_back({3 + 11 * U(r), std::pow(10, std::log10(0.2) + 2 * U(r)), 1 + std::pow(10, -0.7 + 1.6 * U(r)), {-1, -1, -1, -1}});
    const double E[4] = {0.1, 0.3, 0.6, 1.0}; int M = 16; int n = q.size();
    std::vector<Res> o(n * 4 * M); std::vector<double> u(n * M), x(n * M); for (int i = 0; i < n * M; i++) start(r, u[i], x[i]);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < n * 4 * M; i++) { int a = i / (4 * M), e = i / M % 4, s = i % M; Par p{q[a].R, 365 / q[a].L, 1 / q[a].D, E[e]}; o[i] = settle(p, u[a * M + s], x[a * M + s], 2000); }
    double ed[8] = {0, .5, .75, 1.25, 1.75, 2.5, 3.5, 99};
    for (int part = 0; part < 2; part++) for (int m : {8, M}) {
        int a0 = part ? own : 0, a1 = part ? n : own;
        printf("%s, %d starts per set\n  T0 from to | sets | not only yearly at eps 0.1 0.3 0.6 1.0 | yearly and other outcome side by side | several outcomes of any kind\n", part ? "fresh sample" : "the report's 200 sets", m);
        for (int h = 0; h < 7; h++) { int N = 0, A[4] = {0}, B[4] = {0}, G[4] = {0};
            for (int a = a0; a < a1; a++) { double t = T0(q[a].L, q[a].D, q[a].R); if (t < ed[h] || t >= ed[h + 1]) continue; N++;
                for (int e = 0; e < 4; e++) { std::set<int> k; for (int s = 0; s < m; s++) k.insert(o[(a * 4 + e) * M + s].k); A[e] += k.size() > 1 || !k.count(1); B[e] += k.size() > 1 && k.count(1); G[e] += k.size() > 1; } }
            printf("  %5.2f %5.2f | %3d | %3d %3d %3d %3d | %3d %3d %3d %3d | %3d %3d %3d %3d\n", ed[h], ed[h + 1], N, A[0], A[1], A[2], A[3], B[0], B[1], B[2], B[3], G[0], G[1], G[2], G[3]); }
    }
    printf("report's sets where the verdict 'only yearly' differs with the same number of starts (8):\n");
    int diff = 0; for (int a = 0; a < own; a++) for (int e = 0; e < 4; e++) { int w = 0; for (int s = 0; s < 8; s++) w += o[(a * 4 + e) * M + s].k != 1; if ((w > 0) != (q[a].w[e] > 0)) { diff++; if (diff < 40) printf("  L %.2f D %.3f R0 %.3f T0 %.2f eps %.1f: report %d of 8, here %d of 8\n", q[a].L, q[a].D, q[a].R, T0(q[a].L, q[a].D, q[a].R), E[e], q[a].w[e], w); } }
    printf("  total %d of %d\n", diff, own * 4);
    printf("not only yearly with T0 < 0.75:\n");
    for (int a = 0; a < n; a++) if (T0(q[a].L, q[a].D, q[a].R) < 0.75) for (int e = 0; e < 4; e++) { std::map<int, int> k; for (int s = 0; s < M; s++) k[o[(a * 4 + e) * M + s].k]++; if (k.size() > 1 || !k.count(1)) { printf("  %s L %.2f D %.3f R0 %.3f T0 %.3f eps %.1f:", a < own ? "report" : "fresh ", q[a].L, q[a].D, q[a].R, T0(q[a].L, q[a].D, q[a].R), E[e]); for (auto& z : k) printf(" period %d x%d", z.first, z.second); printf("\n"); } }
    printf("several outcomes with T0 < 1.75 (first 25):\n"); int cnt = 0;
    for (int a = 0; a < n; a++) if (T0(q[a].L, q[a].D, q[a].R) < 1.75) for (int e = 0; e < 4; e++) { std::map<int, int> k; for (int s = 0; s < M; s++) k[o[(a * 4 + e) * M + s].k]++; if (k.size() > 1 && cnt++ < 25) { printf("  %s L %.2f D %.3f R0 %.3f T0 %.3f eps %.1f:", a < own ? "report" : "fresh ", q[a].L, q[a].D, q[a].R, T0(q[a].L, q[a].D, q[a].R), E[e]); for (auto& z : k) printf(" period %d x%d", z.first, z.second); printf("\n"); } }
}
