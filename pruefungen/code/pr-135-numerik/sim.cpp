// Task 3: the full ring over long times, two time integrators.
//   sim rk4|sdirk params state steps_per_unit periods out_state every
// rk4:   explicit, variables x, y, z.
// sdirk: L-stable SDIRK of order 4 (Hairer & Wanner, five stages). In M the third variable is the total
//        population x+y+z: all exchange terms cancel by hand, only muS, muI and muR remain. In C it is z.
// Prints t, max/min/mean over the pairs of y_M/y*, max of |state/equilibrium - 1|, smallest component / equilibrium.
#include <algorithm>
#include <cmath>

#include "ring.hpp"

typedef std::vector<double> V;

struct Rk4 {
    const Ring<double> &R;
    int n;
    V k, y, s;
    Rk4(const Ring<double> &R) : R(R), n(R.n), k(6 * n), y(6 * n), s(6 * n) {}
    void f(const V &u, V &d) {
        const double *yC = &u[4 * n], *yM = &u[n];
        for (int c = 0; c < 2; c++) {
            const City<double> q = c ? R.C : R.M;
            const double *x = &u[3 * c * n], *yy = x + n, *z = x + 2 * n, *ph = c ? yM : yC;
            double *dx = &d[3 * c * n], *dy = dx + n, *dz = dx + 2 * n;
            auto one = [&](int j, double p) {
                double w = x[j] * p;
                dx[j] = q.in - q.a * x[j] - q.f * w + q.b * z[j];
                dy[j] = q.s * w - q.r * yy[j];
                dz[j] = q.g * yy[j] - q.e * z[j];
            };
            if (c) {
#pragma GCC ivdep
                for (int j = 0; j < n; j++) one(j, ph[j]);
            } else {
                one(0, ph[n - 1]);
#pragma GCC ivdep
                for (int j = 1; j < n; j++) one(j, ph[j - 1]);
            }
        }
    }
    void step(V &u, double h) {
        const double A[4] = {0, 0.5, 0.5, 1}, B[4] = {1, 2, 2, 1};
        s = u;
        V u0 = u;
        for (int i = 0; i < 4; i++) {
            if (i) for (int m = 0; m < 6 * n; m++) y[m] = u0[m] + h * A[i] * k[m];
            f(i ? y : u0, k);
            for (int m = 0; m < 6 * n; m++) s[m] += h * B[i] / 6 * k[m];
        }
        u = s;
    }
};

struct Sdirk {
    const Ring<double> &R;
    int n;
    double muI[2], muR[2], sy[2], sz[2];
    std::vector<V> K;
    V w, g;
    long its = 0, stages = 0;
    Sdirk(const Ring<double> &R, const double *mI, const double *mR) : R(R), n(R.n), K(5, V(6 * n)), w(6 * n), g(6 * n) {
        for (int c = 0; c < 2; c++) {
            muI[c] = mI[c]; muR[c] = mR[c];
            sy[c] = R.scale[3 * c + 1]; sz[c] = R.scale[3 * c + 2];
        }
    }
    // Third variable in M: N = (sx x + sy y + sz z)/sy with N' = muS (1/sy - rho x) - muI y - muR zz, rho = sx/sy,
    // and zz = sz z/sy = N - y - rho x. Given phi, every stage is a linear 3x3 system, solved exactly.
    void step(V &u, double h) {
        static const double A[5][5] = {{1. / 4},
                                       {1. / 2, 1. / 4},
                                       {17. / 50, -1. / 25, 1. / 4},
                                       {371. / 1360, -137. / 2720, 15. / 544, 1. / 4},
                                       {25. / 24, -49. / 48, 125. / 16, -85. / 12, 1. / 4}};
        const double hg = h / 4;
        V guess = u;
        for (int i = 0; i < 5; i++) {
            w = u;
            for (int l = 0; l < i; l++) {
                double a = h * A[i][l];
                for (int m = 0; m < 6 * n; m++) w[m] += a * K[l][m];
            }
            g = guess;
            double change = 1;
            for (int it = 0; it < 60 && change > 2e-15; it++) {
                change = 0;
                for (int c = 0; c < 2; c++) {
                    const City<double> q = c ? R.C : R.M;
                    const double rho = R.scale[0] / sy[0], mI = muI[0], mR = muR[0], al = 1 / (1 + hg * q.r);
                    const double be = c ? 1 / (1 + hg * q.e) : 1 / (1 + hg * mR);
                    // third compartment entering x' :  bz * (c0 + cy y + cx x)
                    const double bz = c ? q.b : q.b * sy[0] / sz[0], shift = c ? 0 : hg * q.a / sy[0];
                    const double cy = c ? hg * q.g * be : -hg * (mI - mR) * be - 1;
                    const double cx = c ? 0 : -hg * (q.a - mR) * rho * be - rho;
                    const double *wx = &w[3 * c * n], *wy = wx + n, *wq = wx + 2 * n;
                    double *x = &g[3 * c * n], *y = x + n, *qq = x + 2 * n;
                    const double *ph = c ? &g[n] : &g[4 * n];
                    for (int j = 0; j < n; j++) {
                        double p = c ? ph[j] : ph[j ? j - 1 : n - 1];
                        double y0 = wy[j] * al, y1 = al * hg * q.s * p, c0 = (wq[j] + shift) * be;
                        double nx = (wx[j] + hg * q.in + hg * bz * (c0 + cy * y0)) /
                                    (1 + hg * (q.a + q.f * p) - hg * bz * (cx + cy * y1));
                        double ny = y0 + y1 * nx, zz = c0 + cy * ny + cx * nx;
                        change = std::max(change, std::fabs(ny - y[j]) / (std::fabs(ny) + 1e-300));
                        x[j] = nx; y[j] = ny; qq[j] = c ? zz : zz + ny + rho * nx;
                    }
                }
                its++;
            }
            stages++;
            for (int m = 0; m < 6 * n; m++) K[i][m] = (g[m] - w[m]) / hg;
            guess = g;
        }
        u = g;  // stiffly accurate: the last stage is the new value
    }
};

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: see header\n"); return 1; }
    std::string m = argv[1];
    Ring<double> R = read_ring<double>(argv[2]);
    int n = R.n;
    V in = read_state<double>(argv[3], 6 * n), u(6 * n);
    long spu = atol(argv[4]);
    double periods = atof(argv[5]), every = atof(argv[7]);
    for (int j = 0; j < n; j++) for (int c = 0; c < 6; c++) u[c * n + j] = in[6 * j + c];
    double mI[2], mR[2];
    {   // muI, muR are read directly, not formed as r - gamma
        std::ifstream f(argv[2]);
        std::string k, v;
        while (f >> k >> v) {
            if (k == "muIM") mI[0] = atof(v.c_str());
            if (k == "muIC") mI[1] = atof(v.c_str());
            if (k == "muRM") mR[0] = atof(v.c_str());
            if (k == "muRC") mR[1] = atof(v.c_str());
        }
    }
    bool sd = m == "sdirk";
    Rk4 rk(R);
    Sdirk si(R, mI, mR);
    auto to_total = [&](bool fwd) {
        if (!sd) return;
        for (int j = 0; j < n; j++) {
            double &z = u[2 * n + j], o = u[n + j] + R.scale[0] / si.sy[0] * u[j], rat = si.sz[0] / si.sy[0];
            z = fwd ? o + rat * z : (z - o) / rat;
        }
    };
    long block = std::max(1L, (long)std::llround(every * spu)), total = std::llround(periods * spu);
    double h = 1.0 / spu;
    for (long s = 0; s <= total; s += block) {
        double mx = 0, mn = 1e300, mean = 0, dev = 0, low = 1e300;
        for (int j = 0; j < n; j++) { double v = u[n + j]; mx = std::max(mx, v); mn = std::min(mn, v); mean += v / n; }
        for (double v : u) { dev = std::max(dev, std::fabs(v - 1)); low = std::min(low, v); }
        printf("%.4f %.10f %.10f %.10f %.6e %.3e\n", s * h, mx, mn, mean, dev, low);
        fflush(stdout);
        if (!(mx < 1e6) || s >= total) break;
        to_total(true);
        for (long i = 0; i < block; i++) sd ? si.step(u, h) : rk.step(u, h);
        to_total(false);
    }
    if (sd && si.stages) fprintf(stderr, "mean iterations per stage %.2f\n", (double)si.its / si.stages);
    FILE *f = fopen(argv[6], "w");
    for (int j = 0; j < n; j++) for (int c = 0; c < 6; c++) put(f, u[c * n + j]);
    fclose(f);
}
