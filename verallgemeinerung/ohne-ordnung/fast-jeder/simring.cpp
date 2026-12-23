// Limit ring of n pairs: v_j' = m(1 - v_j/(P_{j-1} v_{j-1})), P_j' = c(1 - P_j v_j). Classical RK4, fixed step.
// usage: simring m c t_end steps_per_unit print_every < "n, then n lines v P"  ; prints t, min/max ln v, H = mean(v-1-ln v); last state to stderr
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using V = std::vector<double>;
int n; double m, c;
static void f(const double* __restrict v, const double* __restrict P, double* __restrict a, double* __restrict b) {
  a[0] = m*(1 - v[0]/(P[n-1]*v[n-1]));
  for (int j = 1; j < n; j++) a[j] = m*(1 - v[j]/(P[j-1]*v[j-1]));
  for (int j = 0; j < n; j++) b[j] = c*(1 - P[j]*v[j]);
}
int main(int argc, char** g) {
  m = atof(g[1]); c = atof(g[2]);
  double T = atof(g[3]), S = atof(g[4]), pe = atof(g[5]);
  if (scanf("%d", &n) != 1) return 1;
  V v(n), P(n), x(n), y(n), a[4], b[4];
  for (auto& k : a) k.resize(n);
  for (auto& k : b) k.resize(n);
  for (int j = 0; j < n; j++) if (scanf("%lf %lf", &v[j], &P[j]) != 2) return 1;
  double h = 1/S;
  long N = lround(T*S), q = std::max(1L, lround(pe*S));
  for (long k = 0; k <= N; k++) {
    if (k % q == 0) {
      double lo = 1e300, hi = 0, H = 0;
      for (double z : v) { lo = std::min(lo, z); hi = std::max(hi, z); H += z - 1 - log(z); }
      printf("%.4f %.8f %.8f %.10f\n", k*h, log(lo), log(hi), H/n); fflush(stdout);
      if (!(H == H)) return 2;
      if (H/n < 1e-10) break;
    }
    if (k == N) break;
    f(v.data(), P.data(), a[0].data(), b[0].data());
    const double w[3] = {.5, .5, 1};
    for (int s = 0; s < 3; s++) {
      for (int j = 0; j < n; j++) { x[j] = v[j] + h*w[s]*a[s][j]; y[j] = P[j] + h*w[s]*b[s][j]; }
      f(x.data(), y.data(), a[s+1].data(), b[s+1].data());
    }
    for (int j = 0; j < n; j++) { v[j] += h/6*(a[0][j]+2*a[1][j]+2*a[2][j]+a[3][j]); P[j] += h/6*(b[0][j]+2*b[1][j]+2*b[2][j]+b[3][j]); }
  }
  for (int j = 0; j < n; j++) fprintf(stderr, "%.17g %.17g\n", v[j], P[j]);
}
