// Random networks for `Settling` with a response g, births and deaths in some cities only. Floating point, a hint only.
// Explicit scheme for y, z; the force of infection is a sum over past infections. Build: g++ -O3 -march=native -fopenmp
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
double g(int kind, double x, double b) {
  switch (kind) { case 0: return min(x, b); case 1: return x / (1 + b * x); case 2: return -expm1(-b * x) / b;
    default: return x * exp(-b * x); }   // kind 3 decreases for large x and is not admissible: control
}
struct Out { double err, swing; };
Out one(unsigned seed, int mode, double h, double tmax) {   // 0,1,2: kind of g; 3: control; 4: min, F* at the kink; 5: min, F* on the flat part
  mt19937 R(seed); auto U = [&](double a, double b) { return uniform_real_distribution<>(a, b)(R); };
  int n = mode == 3 ? 1 : 1 + R() % 3; vector<double> c(n), d(n), m(n), T(n), b(n), r(n);
  for (int i = 0; i < n; i++) { c[i] = exp(U(-1.5, 1)); d[i] = exp(U(-3, 1)); m[i] = R() % 2 ? 0 : exp(U(-4, -0.5));
    if (mode == 3) c[i] = 5, d[i] = 5, m[i] = 0;
    T[i] = (c[i] + d[i] + m[i]) / ((c[i] + m[i]) * (d[i] + m[i])); r[i] = exp(U(-1, 1)); }
  int L = int(8 / h); vector<vector<double>> k(n * n); vector<double> K(n * n);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { double de = U(0, 5), w = U(.1, 3), A = (n == 1 || (i + 1) % n == j || R() % 3 == 0) ? exp(U(-1, 1)) : 0;
    if (mode == 3) de = 5, w = .2, A = 1;
    auto& q = k[i * n + j]; q.assign(L, 0); for (int a = 0; a < L; a++) if (a * h >= de && a * h < de + w) q[a] = A * exp(-m[j] * a * h) * h;
    for (double v : q) K[i * n + j] += v; }
  vector<double> v(n, 1), u(n); double rho = 1;             // spectral radius of r_i K_ij, with a shift against periodicity
  for (int s = 0; s < 4000; s++) { double M = 0; for (int i = 0; i < n; i++) { u[i] = v[i]; for (int j = 0; j < n; j++) u[i] += r[i] * K[i * n + j] * v[j]; M = max(M, u[i]); }
    rho = M - 1; for (int i = 0; i < n; i++) v[i] = u[i] / M; }
  double R0 = mode == 3 ? 40 : 1.1 + exp(U(-2, 2)); for (auto& q : k) for (double& x : q) x *= R0 / rho; for (double& x : K) x *= R0 / rho;
  int kind = mode < 4 ? mode : 0;
  auto G = [&](int i, double x) { return r[i] * g(kind, x, b[i]); };
  auto fix = [&] { vector<double> F(n, 10); for (int s = 0; s < 100000; s++) { double D = 0; vector<double> N(n);
      for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) N[i] += K[i * n + j] * G(j, F[j]) / (1 + T[j] * G(j, F[j])); D = max(D, fabs(N[i] - F[i])); }
      F = N; if (D < 1e-14) break; } return F; };
  for (int i = 0; i < n; i++) b[i] = exp(U(-3, 1));
  if (mode == 3) b[0] = 6;
  if (mode >= 4) { fill(b.begin(), b.end(), 1e9); auto F = fix(); for (int i = 0; i < n; i++) b[i] = F[i] * (mode == 4 ? 1 : U(.1, .9)); }
  auto E = fix(); int N = int(tmax / h); vector<vector<double>> J(n, vector<double>(N)); vector<double> y(n), z(n), a0(n), F(n);
  for (int i = 0; i < n; i++) { double p = U(0, 1), q = U(0, 1); y[i] = p * q; z[i] = p * (1 - q); if (R() % 4 == 0) z[i] = 1 - y[i]; }
  a0[R() % n] = exp(U(-8, 1));
  double err = 0, lo = 1e99, hi = 0;
  for (int t = 0; t < N; t++) {
    for (int i = 0; i < n; i++) { F[i] = a0[i] * exp(-t * h); for (int j = 0; j < n; j++) if (K[i * n + j] > 0) { auto& q = k[i * n + j]; int top = min(L, t); double s = 0; for (int a = 1; a < top; a++) s += q[a] * J[j][t - a]; F[i] += s; } }
    for (int i = 0; i < n; i++) { double S = 1 - y[i] - z[i]; J[i][t] = max(0., S) * G(i, F[i]); double yn = y[i] + h * (J[i][t] - (c[i] + m[i]) * y[i]); z[i] += h * (c[i] * y[i] - (d[i] + m[i]) * z[i]); y[i] = yn;
      if (t > .9 * N) { err = max(err, fabs(F[i] / E[i] - 1)); if (i == 0) lo = min(lo, F[0]), hi = max(hi, F[0]); } }
  }
  return {err, (hi - lo) / hi};
}
int main() {
  const char* name[] = {"min(x,b)", "x/(1+bx)", "(1-exp(-bx))/b", "control x exp(-bx), not admissible", "min, F* at the kink", "min, F* on the flat part"};
  for (int mode : {0, 1, 2, 4, 5, 3}) { int N = mode == 3 ? 4 : 200, ok = 0; vector<Out> o(N);
    #pragma omp parallel for schedule(dynamic)
    for (int s = 0; s < N; s++) o[s] = one(1000 * mode + s, mode, .02, 500);
    double w = 0, sw = 0; for (auto& x : o) { ok += x.err < .01; w = max(w, x.err); sw = max(sw, x.swing); }
    if (mode == 3) { printf("%-36s %d runs, relative swing in the last tenth at least %.2f\n", name[mode], N, min_element(o.begin(), o.end(), [](Out a, Out b) { return a.swing < b.swing; })->swing); continue; }
    printf("%-36s %d runs, %d within 1%% of the equilibrium, largest distance %.1e, largest swing at the end %.1e\n", name[mode], N, ok, w, sw);
    for (int s = 0; s < N; s++) if (o[s].err >= .01) { Out a = one(1000 * mode + s, mode, .02, 4000); printf("   run %d until time 4000 instead of 500: distance %.1e\n", s, a.err); } }
}
