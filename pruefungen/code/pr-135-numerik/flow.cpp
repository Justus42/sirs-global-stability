// Flow map over one shift time tau by the Taylor series method (explicit, any order), in double or __float128,
// and its derivative (double, forward variational equations, 6 K seed columns).
//   flow quad|double params state tau steps order out
//   flow jac params state tau steps order out.bin K
// Order of components in files: pair 0 (x_M y_M z_M x_C y_C z_C), pair 1, ...
#include <algorithm>
#include <cmath>
#include <cstring>

#include "ring.hpp"

// Taylor coefficients in t of all components: c[k][comp][pair]
template <class T> struct Series {
    int n, K;
    std::vector<T> d;
    Series(int n, int K) : n(n), K(K), d((size_t)(K + 1) * 6 * n) {}
    T *at(int k, int c) { return &d[((size_t)k * 6 + c) * n]; }
};

template <class T> void city_step(const City<T> &q, int k, const T *x, const T *y, const T *z, const T *xphi, T *x1,
                                  T *y1, T *z1, int n, bool inflow) {
    T h = T(1) / T(k + 1), in = (inflow && k == 0) ? q.in : T(0);
    for (int j = 0; j < n; j++) {
        x1[j] = h * (in - q.a * x[j] - q.f * xphi[j] + q.b * z[j]);
        y1[j] = h * (q.s * xphi[j] - q.r * y[j]);
        z1[j] = h * (q.g * y[j] - q.e * z[j]);
    }
}

// phi for M is y_C of the previous pair, phi for C is y_M of the same pair.
template <class T> void shifted(const T *yC, T *out, int n) {
    out[0] = yC[n - 1];
    memcpy(out + 1, yC, (n - 1) * sizeof(T));
}

template <class T> void series(const Ring<T> &R, Series<T> &S, Series<T> &Phi) {
    int n = R.n;
    std::vector<T> w(n);
    for (int k = 0; k <= S.K; k++) {
        shifted(S.at(k, 4), Phi.at(k, 0), n);
        memcpy(Phi.at(k, 1), S.at(k, 1), n * sizeof(T));
        if (k == S.K) break;
        for (int c = 0; c < 2; c++) {
            std::fill(w.begin(), w.end(), T(0));
            const int B = 50;  // blocks of pairs; threads only pay off for quad
#pragma omp parallel for schedule(static) if (sizeof(T) > 8)
            for (int b = 0; b < n; b += B)
                for (int i = 0; i <= k; i++) {
                    const T *x = S.at(i, 3 * c), *p = Phi.at(k - i, c);
                    for (int j = b; j < std::min(n, b + B); j++) w[j] += x[j] * p[j];
                }
            city_step(c ? R.C : R.M, k, S.at(k, 3 * c), S.at(k, 3 * c + 1), S.at(k, 3 * c + 2), w.data(),
                      S.at(k + 1, 3 * c), S.at(k + 1, 3 * c + 1), S.at(k + 1, 3 * c + 2), n, true);
        }
    }
}

template <class T> void dseries(const Ring<T> &R, Series<T> &S, Series<T> &Phi, Series<T> &D, Series<T> &DPhi) {
    int n = R.n;
    std::vector<T> w(n);
    for (int k = 0; k < S.K; k++) {
        shifted(D.at(k, 4), DPhi.at(k, 0), n);
        memcpy(DPhi.at(k, 1), D.at(k, 1), n * sizeof(T));
        for (int c = 0; c < 2; c++) {
            std::fill(w.begin(), w.end(), T(0));
            for (int i = 0; i <= k; i++) {
                const T *x = S.at(i, 3 * c), *p = Phi.at(k - i, c), *dx = D.at(i, 3 * c), *dp = DPhi.at(k - i, c);
                for (int j = 0; j < n; j++) w[j] += x[j] * dp[j] + dx[j] * p[j];
            }
            city_step(c ? R.C : R.M, k, D.at(k, 3 * c), D.at(k, 3 * c + 1), D.at(k, 3 * c + 2), w.data(),
                      D.at(k + 1, 3 * c), D.at(k + 1, 3 * c + 1), D.at(k + 1, 3 * c + 2), n, false);
        }
    }
}

template <class T> void sum(Series<T> &S, T h) {
    T *x = S.at(0, 0);
    size_t len = (size_t)6 * S.n;
    std::vector<T> acc(S.at(S.K, 0), S.at(S.K, 0) + len);
    for (int k = S.K - 1; k >= 0; k--) {
        const T *c = S.at(k, 0);
        for (size_t j = 0; j < len; j++) acc[j] = acc[j] * h + c[j];
    }
    memcpy(x, acc.data(), len * sizeof(T));
}

template <class T> int run(char **a) {
    Ring<T> R = read_ring<T>(a[2]);
    int n = R.n, steps = atoi(a[5]), K = atoi(a[6]);
    std::vector<T> X = read_state<T>(a[3], 6 * n);
    T h = parse<T>(a[4]) / T(steps);
    Series<T> S(n, K), P(n, K);
    for (int j = 0; j < n; j++)
        for (int c = 0; c < 6; c++) S.at(0, c)[j] = X[6 * j + c];
    for (int s = 0; s < steps; s++) { series(R, S, P); sum(S, h); }
    FILE *f = fopen(a[7], "w");
    for (int j = 0; j < n; j++)
        for (int c = 0; c < 6; c++) put(f, S.at(0, c)[j]);
    fclose(f);
    return 0;
}

int jac(char **a) {
    Ring<double> R = read_ring<double>(a[2]);
    int n = R.n, steps = atoi(a[5]), K = atoi(a[6]), W = atoi(a[8]);  // influence reaches fewer than W pairs
    std::vector<double> X = read_state<double>(a[3], 6 * n);
    double h = atof(a[4]) / steps;
    if (n % W) { fprintf(stderr, "K must divide n\n"); return 1; }
    int cols = 6 * W;
    std::vector<Series<double>> D(cols, Series<double>(n, K)), DP(cols, Series<double>(n, K));
    Series<double> S(n, K), P(n, K);
    for (int j = 0; j < n; j++)
        for (int c = 0; c < 6; c++) S.at(0, c)[j] = X[6 * j + c];
    for (int q = 0; q < cols; q++)
        for (int j = q / 6; j < n; j += W) D[q].at(0, q % 6)[j] = 1;
    for (int s = 0; s < steps; s++) {
        series(R, S, P);
#pragma omp parallel for schedule(static)
        for (int q = 0; q < cols; q++) { dseries(R, S, P, D[q], DP[q]); sum(D[q], h); }
        sum(S, h);
    }
    // dense matrix J[row][col], row/col = 6*pair + comp
    size_t N = 6 * n;
    std::vector<double> J(N * N, 0.0);
    double tail = 0;
    for (int q = 0; q < cols; q++)
        for (int j = 0; j < n; j++) {
            int src = j - ((j - q / 6) % W + W) % W;
            int dist = j - src;
            src = (src + n) % n;
            for (int c = 0; c < 6; c++) {
                double v = D[q].at(0, c)[j];
                J[(size_t)(6 * j + c) * N + 6 * src + q % 6] = v;
                if (dist >= W - 5 && std::fabs(v) > tail) tail = std::fabs(v);
            }
        }
    printf("largest entry at the edge of the influence window: %.2e\n", tail);
    FILE *f = fopen(a[7], "wb");
    fwrite(J.data(), 8, N * N, f);
    fclose(f);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: see header\n"); return 1; }
    std::string m = argv[1];
    if (m == "quad") return run<quad>(argv);
    if (m == "double") return run<double>(argv);
    if (m == "jac" && argc > 8) return jac(argv);
    return 1;
}
