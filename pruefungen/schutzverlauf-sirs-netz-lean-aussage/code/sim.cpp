// SIRS in several cities with arbitrary courses of infectivity, simulated as a renewal equation.
// Usage: sim <stages> <runs> <seed> <dt> <horizon>
// stages = 2: the model of Statement.lean. stages = 20: control, protection of nearly fixed length (not covered).
// Every kernel is a pulse on [tau, tau + width]; bounded support, hence admissible.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef vector<double> V;
static double H(double x) { return x - log(x); }
int main(int, char** v) {
  int q = atoi(v[1]), runs = atoi(v[2]);
  mt19937_64 rng(atoi(v[3]));
  double dt = atof(v[4]), T = atof(v[5]);
  auto U = [&](double a, double b) { return uniform_real_distribution<double>(a, b)(rng); };
  auto LU = [&](double a, double b) { return exp(U(log(a), log(b))); };
  int settled = 0, open_ = 0, mixed = 0, noself = 0, nosus = 0; double worstUp = 0, worst = 0, worstLy = 0; int lyRuns = 0;
  for (int r = 0; r < runs; r++) {
    int n = 2 + rng() % 3;
    vector<V> rate(n, V(q)); V m(n);
    for (int i = 0; i < n; i++) {
      double c = LU(0.2, 3), d = LU(0.2, 3);
      if (q == 2) rate[i] = {c, d}; else for (auto& x : rate[i]) x = q * LU(0.4, 0.6);
      m[i] = U(0, 1) < 0.5 ? 0 : LU(0.01, 0.5) * (q == 2 ? 1 : 0.02);
    }
    bool z0 = false, z1 = false; for (double x : m) (x == 0 ? z0 : z1) = true; mixed += z0 && z1;
    vector<V> K(n, V(n, 0)), tau = K, wid = K;
    bool self = false;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
      bool e = j == (i + 1) % n || U(0, 1) < 0.3;
      if (i == j && U(0, 1) < 0.5) e = false;
      if (e) { K[i][j] = LU(0.1, 10); self |= i == j; tau[i][j] = U(0, q == 2 ? 6 : 2); wid[i][j] = LU(0.05, q == 2 ? 3 : 0.4); }
    }
    noself += !self;
    V x(n, 1); double R = 0;                                  // spectral radius of K + 1, minus 1
    for (int it = 0; it < 20000; it++) { V y(n, 0); double s = 0; for (int i = 0; i < n; i++) { y[i] = x[i]; for (int j = 0; j < n; j++) y[i] += K[i][j] * x[j]; s = max(s, y[i]); } for (int i = 0; i < n; i++) x[i] = y[i] / s; R = s - 1; }
    double R0 = q == 2 ? LU(1.1, 10) : LU(2, 6);
    int L = 0;
    vector<vector<int>> a(n, vector<int>(n)), b = a;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { K[i][j] *= R0 / R; a[i][j] = 1 + int(tau[i][j] / dt); b[i][j] = a[i][j] + 1 + int(wid[i][j] / dt); if (K[i][j] > 0) L = max(L, b[i][j]); }
    // equilibrium of the discretised model
    V D(n, 0), J1(n, 1), F1(n), S1(n);
    for (int i = 0; i < n; i++) { double p = 1; for (double c : rate[i]) { D[i] += p / (c + m[i]); p *= c / (c + m[i]); } }
    for (int it = 0; it < 200000; it++) for (int i = 0; i < n; i++) { F1[i] = 0; for (int j = 0; j < n; j++) F1[i] += K[i][j] * J1[j]; double f = (1 - exp(-F1[i] * dt)) / dt; J1[i] = f / (1 + D[i] * f); S1[i] = 1 - D[i] * J1[i]; }
    // start: infection acts on city 0 only, during one unit of time
    int N = int(T / dt); vector<V> J(n, V(N)), P(n, V(N + 1, 0)), Y(n, V(q, 0));
    bool full = U(0, 1) < 0.5; nosus += full;
    for (int i = 0; i < n; i++) { double u = U(0, 1), s = full ? 1 : U(0, 1); Y[i][0] = s * u; Y[i][1] = s * (1 - u); }
    // weights of the proof
    vector<V> A(n, V(n)); V w(n, 1);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = S1[i] * K[i][j] * J1[j];
    for (int it = 0; it < 100000; it++) { V u(n, 0); double s = 0; for (int j = 0; j < n; j++) { double o = 0; for (int i = 0; i < n; i++) { u[j] += w[i] * A[i][j]; o += A[j][i]; } u[j] = 0.5 * w[j] + 0.5 * u[j] / o; s += u[j]; } for (int j = 0; j < n; j++) w[j] = u[j] / s; }
    double dev1 = 0, dev2 = 0, last = NAN, first = NAN, up = 0;
    for (int t = 0; t < N; t++) {
      double dev = 0; V S(n);
      for (int i = 0; i < n; i++) {
        double F = i == 0 && t * dt < 1 ? 0.01 : 0;
        for (int j = 0; j < n; j++) if (K[i][j] > 0) { int hi = t - a[i][j] + 1, lo = t - b[i][j] + 1; if (hi > 0) F += K[i][j] / (b[i][j] - a[i][j]) * (P[j][hi] - P[j][max(lo, 0)]); }
        F = max(F, 0.0);
        S[i] = 1; for (double y : Y[i]) S[i] -= y;
        S[i] = max(S[i], 0.0);
        J[i][t] = S[i] * (1 - exp(-F * dt)) / dt;
        dev = max(dev, max(fabs(S[i] / S1[i] - 1), fabs(F / F1[i] - 1)));
      }
      if (q == 2 && t > 2 * L + 1 / dt && t % 50 == 0) {      // the function that should fall
        double E = 0; bool ok = true;
        for (int i = 0; i < n; i++) {
          double c = rate[i][0], d = rate[i][1], s = c + d + m[i], rho = S1[i], k = d * (1 - rho) / s, zs = c * (1 - rho) / s, z = Y[i][1];
          if (!(S[i] > 0 && z > 0)) { ok = false; break; }
          E += w[i] * (S[i] - rho * log(S[i]) + k * (z - zs * log(z)));
          for (int j = 0; j < n; j++) if (K[i][j] > 0) for (int l = 1; l < b[i][j]; l++) {
            double G = l < a[i][j] ? 1 : double(b[i][j] - 1 - l) / (b[i][j] - a[i][j]), h = J[j][t - l] / J1[j];
            if (!(h > 1e-300)) ok = false; else E += w[i] * A[i][j] * G * H(h) * dt;
          }
        }
        if (ok) { if (!isnan(last)) up = max(up, E - last); if (isnan(first)) first = E; last = E; }
      }
      for (int i = 0; i < n; i++) {
        P[i][t + 1] = P[i][t] + J[i][t];
        double in = J[i][t];
        for (int k = 0; k < q; k++) { double o = rate[i][k] * Y[i][k]; Y[i][k] += dt * (in - o - m[i] * Y[i][k]); in = o; }
      }
      if (t > N * 0.45 && t < N * 0.55) dev1 = max(dev1, dev);
      if (t > N * 0.9) dev2 = max(dev2, dev);
    }
    if (!isnan(first) && first - last > 1e-6) { lyRuns++; worstLy = max(worstLy, up / (first - last)); }
    bool ok = dev2 < 1e-3; settled += ok; worst = max(worst, dev2);
    if (!ok) { open_++; worstUp = max(worstUp, dev2 / dev1); if (open_ <= 12) printf("  not yet: n=%d R0=%.2f deviation in the middle %.3g, at the end %.3g\n", n, R0, dev1, dev2); }
  }
  printf("stages=%d runs=%d dt=%g T=%g: settled %d, others %d (largest end/middle %.3g)\n", q, runs, dt, T, settled, open_, worstUp);
  printf("  births in some cities only: %d, no city infects itself: %d, nobody susceptible at the start: %d\n", mixed, noself, nosus);
  if (q == 2) printf("  function of the proof, %d runs: largest single rise / total fall = %.2g\n", lyRuns, worstLy);
}
