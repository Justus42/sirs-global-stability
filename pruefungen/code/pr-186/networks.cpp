// Networks, own integrator (Dormand-Prince 5(4), logs of infected, susceptible).  usage: networks equal|random|search|sairs|sync|example
#include "season.hpp"
#include <cstring>
struct Net { int m; bool two = false; double R[5], g[5], d[5], ph[5] = {0}, W[5][5], eps; double al = 0, ka = 0, ga = 0; };
static int dim(const Net& n) { return n.m * (n.two ? 3 : 2); }
static void f(const Net& n, double t, const double* s, double* o) {
    int m = n.m; double y[5], top = s[0];   // y in units of exp(top): only ratios matter below, and exp(s) alone would underflow in deep troughs
    for (int i = 0; i < m; i++) { top = std::max(top, s[i]); if (n.two) top = std::max(top, s[2 * m + i]); }
    double unit = std::exp(top);
    for (int i = 0; i < m; i++) y[i] = std::exp(s[i] - top) + (n.two ? std::exp(s[2 * m + i] - top) : 0);
    for (int i = 0; i < m; i++) {
        double q = 0; for (int j = 0; j < m; j++) q += n.W[i][j] * y[j];
        q *= n.R[i] * n.g[i] * (1 + n.eps * std::cos(2 * M_PI * (t - n.ph[i])));
        double x = s[m + i];
        if (!n.two) o[i] = x * q / y[i] - n.g[i];
        else { double a = std::exp(s[i] - top); o[i] = x * q / a - n.al - n.ka; o[2 * m + i] = n.al * a / (y[i] - a) - n.ga; }
        o[m + i] = n.d[i] * (1 - x - y[i] * unit) - x * q * unit;
    }
}
static void yearn(const Net& n, double* s, double tol, double& h) {
    static const double A[7][6] = {{0}, {1. / 5}, {3. / 40, 9. / 40}, {44. / 45, -56. / 15, 32. / 9}, {19372. / 6561, -25360. / 2187, 64448. / 6561, -212. / 729},
        {9017. / 3168, -355. / 33, 46732. / 5247, 49. / 176, -5103. / 18656}, {35. / 384, 0, 500. / 1113, 125. / 192, -2187. / 6784, 11. / 84}};
    static const double C[7] = {0, .2, .3, .8, 8. / 9, 1, 1}, E[7] = {71. / 57600, 0, -71. / 16695, 71. / 1920, -17253. / 339200, 22. / 525, -1. / 40};
    int N = dim(n); double k[7][15], w[15], t = 0; f(n, 0, s, k[0]);
    while (t < 1) { bool end = false; double hh = std::min(h, 0.02); if (t + hh >= 1 - 1e-13) { hh = 1 - t; end = true; }
        for (int i = 1; i < 7; i++) { for (int l = 0; l < N; l++) { double q = 0; for (int j = 0; j < i; j++) q += A[i][j] * k[j][l]; w[l] = s[l] + hh * q; } f(n, t + C[i] * hh, w, k[i]); }
        double err = 0; for (int l = 0; l < N; l++) { double q = 0; for (int j = 0; j < 7; j++) q += E[j] * k[j][l]; double v = std::fabs(hh * q) / tol; if (!(v < 1e300)) { err = INFINITY; break; } err = std::max(err, v); }   // std::max alone would swallow NaN
        if (!(err < 1e300)) { h = hh / 10; if (h < 1e-15) { s[0] = NAN; return; } continue; }
        if (err <= 1) { for (int l = 0; l < N; l++) { s[l] = w[l]; k[0][l] = k[6][l]; } t = end ? 1 : t + hh; }
        if (!end || err > 1) h = hh * std::min(5., std::max(.2, .9 * std::pow(std::max(err, 1e-10), -.2))); }
}
// smallest period k <= 48; settled when successive repeats agree to 1e-6, at the end 1e-4
// returns -1 for a run that broke down (never counted as a rhythm)
static int run(const Net& n, double* s, int T, double tol = 1e-9) {
    int N = dim(n), K = 48; std::vector<std::vector<double>> H; double h = 1e-4;
    for (int t = 0; t < T; t++) { yearn(n, s, tol, h); for (int l = 0; l < N; l++) if (!(std::fabs(s[l]) < 1e300)) return -1; H.emplace_back(s, s + N);
        if ((t + 1) % 150 == 0 || t == T - 1) for (int k = 1; k <= K; k++) { double w = 0; int L = H.size();
            for (int i = L - 2 * k; i < L && w < 1e-3; i++) for (int l = 0; l < N; l++) w = std::max(w, std::fabs(H[i][l] - H[i - k][l]));
            if (w < (t == T - 1 ? 1e-4 : 1e-6)) {   // a fading swing around a shorter rhythm must not count as a k-year rhythm
                bool real = true;
                for (int j = 1; j < k; j++) if (k % j == 0) { double v = 0; for (int i = L - k; i < L; i++) for (int l = 0; l < N; l++) v = std::max(v, std::fabs(H[i][l] - H[i - j][l])); if (v < 1e-3) { real = false; if (t == T - 1) return j; break; } }
                if (real) return k; break; } } }
    return 0;
}
static std::string show(const std::map<int, int>& k) { std::string s; for (auto& z : k) s += (s.size() ? "," : "") + std::to_string(z.first) + "x" + std::to_string(z.second); return s; }
static void init(std::mt19937_64& r, const Net& n, double* s) { for (int i = 0; i < n.m; i++) { start(r, s[i], s[n.m + i]); if (n.two) s[2 * n.m + i] = s[i]; } }
int main(int c, char** v) {
    std::string M = v[1]; std::mt19937_64 r(31337); std::uniform_real_distribution<double> U(0, 1);
    if (M == "sync") {   // equal cities put on the 5-year rhythm of one city, then each city disturbed by up to 1, 5, 20 percent
        Par p{1.3, 365 / 4.8, 0.1, 0.05}; Res z; do { double u, x; start(r, u, x); z = settle(p, u, x, 3000); } while (z.k != 5);
        for (int m : {2, 4}) for (double q : {.0001, .001, .003, .01}) for (double a : {.01, .05, .2}) { std::vector<int> o(16); std::vector<std::array<double, 15>> s0(16);
            for (auto& s : s0) for (int i = 0; i < m; i++) { s[i] = z.u + a * (2 * U(r) - 1); s[m + i] = z.x * (1 + a / 5 * (2 * U(r) - 1)); }
            Net n; n.m = m; n.eps = .05; for (int i = 0; i < m; i++) { n.R[i] = 1.3; n.g[i] = 365 / 4.8; n.d[i] = .1; for (int j = 0; j < m; j++) n.W[i][j] = i == j ? 1 - q : q / (m - 1); }
            #pragma omp parallel for schedule(dynamic)
            for (int i = 0; i < 16; i++) o[i] = run(n, s0[i].data(), 2500);
            std::map<int, int> k; for (int i : o) k[i]++; printf("%d cities, share %.4f, disturbance %.2f: period x starts %s\n", m, q, a, show(k).c_str()); }
        return 0;
    }
    if (M == "example") {   // rounded cases from the search: two strongly linked cities, each alone only yearly, together not
        struct X { double L1, D1, R1, L2, D2, R2, q, e; } xs[] = {{5, .63, 1.8, 8.2, 27.5, 2.7, .44, .15}, {7.3, 1.2, 3.3, 9.4, 11, 1.45, .48, .3}, {7.6, 2.3, 5, 8.8, 27, 1.5, .4, .3}};
        for (auto& w : xs) { std::map<int, int> k[3]; for (int part = 0; part < 3; part++) { Net n; n.eps = w.e; n.m = part == 2 ? 2 : 1;
                double R[2] = {w.R1, w.R2}, L[2] = {w.L1, w.L2}, D[2] = {w.D1, w.D2};
                for (int i = 0; i < n.m; i++) { int c = part == 2 ? i : part; n.R[i] = R[c]; n.g[i] = 365 / L[c]; n.d[i] = 1 / D[c]; for (int j = 0; j < n.m; j++) n.W[i][j] = n.m == 1 ? 1 : i == j ? 1 - w.q : w.q; }
                std::vector<int> o(100); std::vector<std::array<double, 15>> s0(100); for (auto& s : s0) init(r, n, s.data());
                #pragma omp parallel for schedule(dynamic)
                for (int i = 0; i < 100; i++) o[i] = run(n, s0[i].data(), 3000);
                for (int i : o) k[part][i]++; }
            printf("L %.1f D %.2f R0 %.2f with L %.1f D %.1f R0 %.2f, share %.2f, eps %.2f: alone %s and %s, together %s\n", w.L1, w.D1, w.R1, w.L2, w.D2, w.R2, w.q, w.e, show(k[0]).c_str(), show(k[1]).c_str(), show(k[2]).c_str()); }
        return 0;
    }
    if (M == "equal" || M == "sairs") {
        std::vector<Net> z; std::vector<std::string> t; char b[200];
        auto add = [&](int m, double q, bool two, double R, double e) { Net n; n.m = m; n.two = two; n.eps = e; for (int i = 0; i < m; i++) { n.R[i] = R; n.g[i] = 365 / 4.8; n.d[i] = 0.1; for (int j = 0; j < m; j++) n.W[i][j] = m == 1 ? 1 : i == j ? 1 - q : q / (m - 1); }
            if (two) { n.al = n.ka = 365 / 3.; n.ga = 365 / 6.6; } z.push_back(n); snprintf(b, 200, "%s %d cities, share %.3f, R0 %.1f, eps %.2f", two ? "SAIRS" : "SIRS", m, q, R, e); t.push_back(b); };
        if (M == "equal") { add(1, 0, 0, 1.3, .05); for (double q : {.001, .003, .01, .1}) add(2, q, 0, 1.3, .05); for (double q : {.001, .01, .1}) add(4, q, 0, 1.3, .05); }
        else for (double R : {1.3, 1.6, 2.}) for (double e : {.03, .05, .07, .1, .2}) add(1, 0, 1, R, e);
        int S = 60; std::vector<int> o(z.size() * S), sy(o.size()); std::vector<std::array<double, 15>> s0(o.size()); for (size_t i = 0; i < o.size(); i++) init(r, z[i / S], s0[i].data());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < o.size(); i++) { o[i] = run(z[i / S], s0[i].data(), 2500); double w = 0; for (int j = 1; j < z[i / S].m; j++) w = std::max(w, std::fabs(s0[i][j] - s0[i][0])); sy[i] = w < 1e-3; }
        for (size_t i = 0; i < z.size(); i++) { std::map<int, int> k; int q = 0; for (int j = 0; j < S; j++) { k[o[i * S + j]]++; q += sy[i * S + j]; } printf("%s: period x starts %s; in step %d of %d\n", t[i].c_str(), show(k).c_str(), q, S); }
    } else {
        bool se = M == "search"; int Z = se ? 300 : 60, S = se ? 4 : 12; std::vector<double> E = se ? std::vector<double>{.15, .3} : std::vector<double>{.05, .15, .3};
        std::vector<Net> z(Z); std::vector<double> sh(Z);
        for (int a = 0; a < Z; a++) { Net& n = z[a]; n.m = se ? 2 : 2 + int(4 * U(r)); double q = se ? std::pow(10, -1.5 + 1.2 * U(r)) : std::pow(10, -3 + 2.5 * U(r)); sh[a] = q;
            for (int i = 0; i < n.m; i++) for (;;) { n.R[i] = 1.4 + 3.6 * U(r); n.g[i] = 365 / (4 + 6 * U(r)); double D = std::pow(10, se ? std::log10(.3) + std::log10(100.) * U(r) : std::log10(.5) + std::log10(16.) * U(r)); n.d[i] = 1 / D; double T = T0(365 / n.g[i], D, n.R[i]);
                if (!se || (i == 0 ? T < .7 : T > 3)) break; }
            for (int i = 0; i < n.m; i++) { n.ph[i] = !se && a % 2 && i >= n.m / 2. ? .5 : 0; double w = 0; for (int j = 0; j < n.m; j++) if (j != i) w += n.W[i][j] = .1 + .9 * U(r); for (int j = 0; j < n.m; j++) if (j != i) n.W[i][j] *= q / w; n.W[i][i] = 1 - q; } }
        struct J { int a, e, city, s; std::array<double, 15> x; int k; }; std::vector<J> q;
        for (int a = 0; a < Z; a++) for (int s = 0; s < S; s++) { std::array<double, 15> x; init(r, z[a], x.data()); for (int e = 0; e < (int)E.size(); e++) { q.push_back({a, e, -1, s, x, 0}); for (int i = 0; i < z[a].m; i++) { std::array<double, 15> y; y[0] = x[i]; y[1] = x[z[a].m + i]; q.push_back({a, e, i, s, y, 0}); } } }
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < q.size(); i++) { Net n = z[q[i].a]; n.eps = E[q[i].e]; if (q[i].city >= 0) { int c = q[i].city; Net o; o.m = 1; o.eps = n.eps; o.R[0] = n.R[c]; o.g[0] = n.g[c]; o.d[0] = n.d[c]; o.W[0][0] = 1; n = o; } q[i].k = run(n, q[i].x.data(), 1500); }
        std::map<std::array<int, 3>, std::map<int, int>> k; std::map<std::array<int, 2>, std::vector<std::array<double, 15>>> yr; for (auto& w : q) { k[{w.a, w.e, w.city}][w.k]++; if (w.city < 0 && w.k == 1) yr[{w.a, w.e}].push_back(w.x); }
        auto ann = [](const std::map<int, int>& m) { return m.size() == 1 && m.count(1); };
        for (int e = 0; e < (int)E.size(); e++) { int cit = 0, cn = 0, any = 0, nn = 0, all = 0, bad = 0, multi = 0, two = 0;
            for (int a = 0; a < Z; a++) { int b = 0; for (int i = 0; i < z[a].m; i++) { cit++; b += !ann(k[{a, e, i}]); } auto& w = k[{a, e, -1}]; cn += b; any += b > 0; all += b == 0; nn += !ann(w); multi += w.size() > 1;
                for (auto& y : yr[{a, e}]) { double D = 0; for (int l = 0; l < 2 * z[a].m; l++) D = std::max(D, std::fabs(y[l] - yr[{a, e}][0][l])); if (D > 1e-2) { two++; break; } }
                if (b == 0 && !ann(w)) { if (bad++ < 6) { printf("  not yearly although every city alone is: eps %.2f share %.3f period x starts %s |", E[e], sh[a], show(w).c_str()); for (int i = 0; i < z[a].m; i++) printf(" (L %.2f d, D %.2f y, R0 %.2f, T0 %.2f)", 365 / z[a].g[i], 1 / z[a].d[i], z[a].R[i], T0(365 / z[a].g[i], 1 / z[a].d[i], z[a].R[i])); printf("\n"); } } }
            printf("eps %.2f: %d cities, alone not only yearly %d (%.0f %%); %d networks: with at least one such city %d, network itself not only yearly %d (%.0f %%); all cities alone yearly %d, of these network not yearly %d; networks with several periods %d, with two yearly rhythms %d\n", E[e], cit, cn, 100. * cn / cit, Z, any, nn, 100. * nn / Z, all, bad, multi, two); }
    }
}
