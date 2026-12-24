// Smallest eps with a stable multi-year rhythm, and the "never" cells, for the disease table.
// 35 eps values up to 1, 32 starts each; every stable cycle found is continued downwards by Newton (steps 0.5 %).
#include "season.hpp"
#include <cstring>
struct C { const char* n; double L, D, R; };
int main(int argc, char** argv) {   // optional argument: only this row (0 ...)
    std::vector<C> cs;
    for (double D : {0.75, 1.5, 3.2}) for (double R : {3., 5., 8.2}) cs.push_back({"Covid", 7, D, R});
    for (double D : {3.5, 5., 7., 10.}) for (double R : {1.3, 1.6, 2., 3.}) cs.push_back({"influenza", 4.8, D, R});
    for (double D : {0.5, 1.}) for (double R : {1.5, 3., 5.}) cs.push_back({"RSV", 10, D, R});
    for (double D : {0.75, 1., 2.}) for (double R : {1.5, 2., 3.}) cs.push_back({"seasonal CoV", 7, D, R});
    std::vector<double> E;
    for (double e = 0.01; e < 0.1; e += 0.01) E.push_back(e);
    for (double e = 0.1; e < 0.401; e += 0.025) E.push_back(e);
    for (double e = 0.45; e < 1.001; e += 0.05) E.push_back(e);
    int M = 32, nE = E.size();
    printf("eps grid: %d values, %d starts each\n", nE, M);
    printf("disease L D R0 T0 | yearly rhythm (followed from eps = 0) unstable from | smallest eps with a stable multi-year rhythm (period, peak, trough) | first eps with chaos (Lyapunov > 0.01) | eps where yearly and other outcomes coexist | eps where two different non-yearly outcomes coexist, no yearly\n");
    int row = 0;
    for (auto& c : cs) {
        if (argc > 1 && row++ != atoi(argv[1])) continue;
        double g = 365 / c.L, d = 1 / c.D;
        // yearly rhythm
        double y = d * (1 - 1 / c.R) / (g + d), u = std::log(y), x = 1 / c.R, loc = INFINITY;
        for (double e = 0, st = 0.0025; e < 1 && st > 1e-7;) { Par p{c.R, g, d, std::min(e + st, 1.0)}; Cycle q = newton(p, u, x, 1);
            if (!q.ok) { st /= 2; continue; } e = p.eps; if (q.m >= 1) { loc = e; break; } u = q.u; x = q.x; }
        std::vector<Res> o(nE * M); std::vector<double> U(M), X(M); std::vector<double> ly(nE * M, -1);
        std::mt19937_64 r(77); for (int i = 0; i < M; i++) start(r, U[i], X[i]);
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < nE * M; i++) { Par p{c.R, g, d, std::min(E[i / M], 1.0)}; o[i] = settle(p, U[i % M], X[i % M], 2500);
            if (o[i].k == 0 && i % M < 8) ly[i] = lyapunov(p, o[i].u, o[i].x, 1000); }
        // distinct cycles
        std::vector<std::pair<int, Res>> z; std::set<std::pair<int, long>> seen;
        for (int i = 0; i < nE * M; i++) if (o[i].k > 1 && seen.insert({(i / M) * 100 + o[i].k, std::lround(o[i].low * 50)}).second) z.push_back({i / M, o[i]});
        std::vector<double> lo(z.size()); std::vector<Res> w(z.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < z.size(); i++) { double e = E[z[i].first], u = z[i].second.u, x = z[i].second.x; int k = z[i].second.k; double st = 0.995;
            while (st < 0.99999) { Par p{c.R, g, d, e * st}; Cycle q = newton(p, u, x, k, 0.3);
                bool good = q.ok && q.m < 1;
                if (good) for (int j = 1; j < k; j++) if (k % j == 0) { double s[2] = {q.u, q.x}; flow<2>(p, s, j); if (std::fabs(s[0] - q.u) + std::fabs(s[1] - q.x) < 1e-5) good = false; }
                if (good) { e *= st; u = q.u; x = q.x; } else st = 1 - (1 - st) / 8; }
            Par p{c.R, g, d, e}; Stat t; double s[2] = {u, x}; flow<2>(p, s, k, &t); lo[i] = e; w[i].k = k; w[i].top = t.top; w[i].low = t.low; }
        int b = -1; for (size_t i = 0; i < z.size(); i++) if (b < 0 || lo[i] < lo[b]) b = i;
        double ch = INFINITY; std::string co, c2;
        for (int e = 0; e < nE; e++) { std::set<int> k; std::set<std::pair<int, long>> v; for (int i = 0; i < M; i++) { k.insert(o[e * M + i].k); if (ly[e * M + i] > 0.01) ch = std::min(ch, E[e]); }
            char t[80]; if (k.size() > 1) { snprintf(t, 80, " %.3g:", E[e]); std::string s = t; for (int q : k) s += std::to_string(q) + ","; s.pop_back(); (k.count(1) ? co : c2) += s; } }
        printf("%-12s %4.1f %5.2f %3.1f T0=%.2f | %.4f | ", c.n, c.L, c.D, c.R, T0(c.L, c.D, c.R), loc);
        if (b < 0) printf("none up to 1"); else printf("%.4f (%d y, %.1e, %.0e)", lo[b], w[b].k, w[b].top, std::exp(w[b].low));
        printf(" | %g |%s |%s\n", ch, co.c_str(), c2.c_str()); fflush(stdout);
    }
}
