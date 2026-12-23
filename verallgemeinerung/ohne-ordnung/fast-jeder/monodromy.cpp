// Second method: monodromy in the original SIRS variables, by time stepping only.
// Ring of n blocks of K cities. Integrates the equations and their linearisation (all 3Kn directions) with RK4 over the time tau,
// then rotates back by one block. stdin as for fullsim (K n, rates, state). usage: monodromy tau steps out.bin
// out.bin: end state (rotated), time derivative there (not rotated), matrix (rotated), as doubles; index i = 3Kj + 3k + c.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using V = std::vector<double>;
int K, n, N; double R[8][7];
static void f(const V& X, V& D) {
  for (int j = 0; j < n; j++) for (int k = 0; k < K; k++) {
    int i = 3*(K*j+k), p = (i-3+N)%N+1;
    double I = R[k][5]*X[i]*X[p];
    D[i] = R[k][0]*(1-X[i])-I+R[k][3]*X[i+2];
    D[i+1] = I-(R[k][1]+R[k][2])*X[i+1];
    D[i+2] = R[k][1]*X[i+1]-(R[k][3]+R[k][4])*X[i+2];
  }
}
const int W = 60;                                                     // columns handled together
static void df(const V& X, const double* A, double* B) {               // A, B: N x W
  for (int j = 0; j < n; j++) for (int k = 0; k < K; k++) {
    int i = 3*(K*j+k), p = (i-3+N)%N+1;
    double a = R[k][5]*X[p], b = R[k][5]*X[i], mu = R[k][0], g = R[k][1], r = R[k][1]+R[k][2], d = R[k][3], e = R[k][3]+R[k][4];
    const double *__restrict x = A+i*W, *__restrict y = A+(i+1)*W, *__restrict z = A+(i+2)*W, *__restrict q = A+p*W;
    double *__restrict u = B+i*W, *__restrict v = B+(i+1)*W, *__restrict w = B+(i+2)*W;
    for (int c = 0; c < W; c++) {
      double I = a*x[c]+b*q[c];
      u[c] = -mu*x[c]-I+d*z[c]; v[c] = I-r*y[c]; w[c] = g*y[c]-e*z[c];
    }
  }
}
int main(int c, char** g) {
  double tau = atof(g[1]); int S = atoi(g[2]); double h = tau/S;
  if (scanf("%d %d", &K, &n) != 2) return 1;
  N = 3*K*n;
  for (int k = 0; k < K; k++) for (int i = 0; i < 7; i++) if (scanf("%lf", &R[k][i]) != 1) return 1;
  V X(N);
  for (auto& x : X) if (scanf("%lf", &x) != 1) return 1;
  std::vector<V> P(3*S+1, V(N));                                      // the three stage states of every step
  V k1(N), k2(N), k3(N), k4(N);
  for (int s = 0; s < S; s++) {
    V &A = P[3*s], &B = P[3*s+1], &C = P[3*s+2], Z(N);
    A = X; f(X, k1);
    for (int i = 0; i < N; i++) B[i] = X[i]+.5*h*k1[i];
    f(B, k2);
    for (int i = 0; i < N; i++) C[i] = X[i]+.5*h*k2[i];
    f(C, k3);
    for (int i = 0; i < N; i++) Z[i] = X[i]+h*k3[i];
    f(Z, k4);
    for (int i = 0; i < N; i++) X[i] += h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
  }
  V M((size_t)N*N);
  #pragma omp parallel for schedule(dynamic)
  for (int c0 = 0; c0 < N; c0 += W) {
    V D((size_t)N*W), Z(D), a(D), b(D), cc(D), d(D), F(N), k(N), Q(N);
    for (int i = c0; i < std::min(N, c0+W); i++) D[(size_t)i*W+i-c0] = 1;
    for (int s = 0; s < S; s++) {
      const V &A = P[3*s], &B = P[3*s+1], &C = P[3*s+2];
      f(C, k);
      for (int i = 0; i < N; i++) Q[i] = A[i]+h*k[i];
      df(A, D.data(), a.data());
      for (size_t i = 0; i < D.size(); i++) Z[i] = D[i]+.5*h*a[i];
      df(B, Z.data(), b.data());
      for (size_t i = 0; i < D.size(); i++) Z[i] = D[i]+.5*h*b[i];
      df(C, Z.data(), cc.data());
      for (size_t i = 0; i < D.size(); i++) Z[i] = D[i]+h*cc[i];
      df(Q, Z.data(), d.data());
      for (size_t i = 0; i < D.size(); i++) D[i] += h/6*(a[i]+2*b[i]+2*cc[i]+d[i]);
    }
    for (int i = 0; i < N; i++) for (int q = 0; q < W && c0+q < N; q++) M[(size_t)((i-3*K+N)%N)*N+c0+q] = D[(size_t)i*W+q];
  }
  f(X, k1);
  V Y(N);
  for (int i = 0; i < N; i++) Y[(i-3*K+N)%N] = X[i];
  FILE* o = fopen(g[3], "wb");
  fwrite(Y.data(), 8, N, o); fwrite(k1.data(), 8, N, o); fwrite(M.data(), 8, M.size(), o); fclose(o);
}
