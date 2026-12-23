// Direct simulation of the original SIRS equations on a ring of n blocks of K cities, classical RK4 with fixed step.
//   x' = muS(1-x) - w x Y + delta z,  y' = w x Y - (gamma+muI) y,  z' = gamma y - (delta+muR) z,   Y = y of the previous city.
// stdin: K n, then K lines "muS gamma muI delta muR w ystar", then n*K lines "x y z" (block by block).
// usage: fullsim t_end steps_per_unit print_every ; prints t, min and max of ln(y/y*) in the last city type, H = mean(v-1-ln v), v = y/y*.
// The final state goes to stderr. Nothing in here knows about waves.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
const int MK = 8;
int K, n; double R[MK][7];
using V = std::vector<double>;
static void rhs(const V& X, V& D) {           // layout X[(3k+c)*n + j], k city type, c = x,y,z
  for (int k = 0; k < K; k++) {
    const double *__restrict x = &X[(3*k)*n], *__restrict y = &X[(3*k+1)*n], *__restrict z = &X[(3*k+2)*n];
    double *__restrict a = &D[(3*k)*n], *__restrict b = &D[(3*k+1)*n], *__restrict c = &D[(3*k+2)*n];
    const double muS = R[k][0], g = R[k][1], r = R[k][1]+R[k][2], d = R[k][3], e = R[k][3]+R[k][4], w = R[k][5];
    const double *Y = &X[(3*((k+K-1)%K)+1)*n];
    auto one = [&](int j, double yy) {
      double I = w*x[j]*yy;
      a[j] = muS*(1-x[j]) - I + d*z[j]; b[j] = I - r*y[j]; c[j] = g*y[j] - e*z[j];
    };
    if (k) for (int j = 0; j < n; j++) one(j, Y[j]);
    else { one(0, Y[n-1]); for (int j = 1; j < n; j++) one(j, Y[j-1]); }
  }
}
int main(int c, char** a) {
  double T = atof(a[1]), S = atof(a[2]), pe = atof(a[3]), h = 1/S;
  if (scanf("%d %d", &K, &n) != 2) return 1;
  for (int k = 0; k < K; k++) for (int i = 0; i < 7; i++) if (scanf("%lf", &R[k][i]) != 1) return 1;
  size_t N = 3*K*n;
  V X(N), Z(N), k1(N), k2(N), k3(N), k4(N);
  for (int j = 0; j < n; j++) for (int i = 0; i < 3*K; i++) if (scanf("%lf", &X[i*n+j]) != 1) return 1;
  long M = lround(T*S), q = std::max(1L, lround(pe*S));
  for (long s = 0; s <= M; s++) {
    if (s % q == 0) {
      double lo = 1e300, hi = 0, H = 0;
      for (int j = 0; j < n; j++) { double v = X[(3*K-2)*n+j]/R[K-1][6]; lo = std::min(lo, v); hi = std::max(hi, v); H += v-1-log(v); }
      printf("%.4f %.7f %.7f %.9f\n", s*h, log(lo), log(hi), H/n); fflush(stdout);
      if (!(H == H) || H/n < 1e-9) break;
    }
    if (s == M) break;
    rhs(X, k1);
    for (size_t i = 0; i < N; i++) Z[i] = X[i]+.5*h*k1[i];
    rhs(Z, k2);
    for (size_t i = 0; i < N; i++) Z[i] = X[i]+.5*h*k2[i];
    rhs(Z, k3);
    for (size_t i = 0; i < N; i++) Z[i] = X[i]+h*k3[i];
    rhs(Z, k4);
    for (size_t i = 0; i < N; i++) X[i] += h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
  }
  for (int j = 0; j < n; j++) for (int i = 0; i < 3*K; i++) fprintf(stderr, "%.17g%c", X[i*n+j], i == 3*K-1 ? '\n' : ' ');
}
