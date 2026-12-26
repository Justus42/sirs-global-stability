// Rigorous return map for Tudor's SIR model with three age groups, for whole sets of starts.
//
// Interval arithmetic in double precision with outward rounding (the FPU rounds up all the
// time, an interval stores its negated lower end), Taylor steps with a Picard enclosure for
// the remainder, sets as doubletons  m + C r0 + B r  (Lohner). No library is used.
//
// Coordinates: z = (S_1, S_2, S_3, v_1, v_2, v_3), S_i divided by its equilibrium value and
// v_i = log(I_i / I_i*). The equilibrium is (1,1,1,0,0,0).
//     S_i' = a_i + b_i S_{i-1} - c_i S_i - S_i M_i,              M_i = sum_j m_ij exp(v_j)
//     v_i' = k_i S_i L_i + g_i exp(v_{i-1}-v_i) - e_i,           L_i = sum_j m_ij exp(v_j-v_i)
//
// Section Sigma = {v_3 = 0, v_3' > 0}, coordinates on Sigma:
//     u = l.(z - E),    w_i = z_i - c_i(u) for z_i in {S_1, S_2, v_1, v_2}, c_i polynomials.
// Tube N = {UA <= u <= UB, |w_i| <= R_i}.
//
// Input (stdin): parameters and coordinates as pairs of doubles enclosing the exact values,
// written by region.py. Commands: see main().
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <atomic>
#include <mutex>
#include <vector>
using std::max; using std::min;

struct Fail : std::runtime_error { using std::runtime_error::runtime_error; };

// ---------------------------------------------------------------- intervals, rounding upward
struct I { double n, h; I() : n(0), h(0) {} I(double x) : n(-x), h(x) {} I(double neglo, double hi) : n(neglo), h(hi) {}
  double lo() const { return -n; } double hi() const { return h; } };
static inline I mk(double lo, double hi) { return I(-lo, hi); }
static inline I operator+(I a, I b) { return I(a.n + b.n, a.h + b.h); }
static inline I operator-(I a) { return I(a.h, a.n); }
static inline I operator-(I a, I b) { return I(a.n + b.h, a.h + b.n); }
static inline I operator*(I a, I b) {
  double al = -a.n, bl = -b.n, na = -a.h;                    // exact negations
  return I(max(max(a.n * b.h, a.h * b.n), max(na * b.h, al * b.n)),
           max(max(a.h * b.h, a.n * b.n), max(al * b.h, a.h * bl))); }
static inline I& operator+=(I& a, I b) { a = a + b; return a; }
static inline I inv(I a) { if (!(a.lo() > 0) && !(a.h < 0)) throw Fail("division by zero");
  double d = -a.h; return I(1.0 / d, 1.0 / a.lo()); }
static inline I operator/(I a, I b) { return a * inv(b); }
static inline I hull(I a, I b) { return I(max(a.n, b.n), max(a.h, b.h)); }
static inline I sym(double r) { return I(r, r); }
static inline double mag(I a) { return a.n > a.h || a.n != a.n ? a.n : a.h; }   // keeps NaN
static inline double wid(I a) { return a.n + a.h; }
static inline double midp(I a) { double x = 0.5 * (a.h - a.n); return x; }  // any point will do
static inline bool inside(I a, I b) { return a.n < b.n && a.h < b.h; }       // interior
static inline bool sane(I a) { return std::isfinite(a.n) && std::isfinite(a.h); }

static I expi(I x) {                                          // monotone: treat both ends
  auto pt = [](double t) {                                    // enclosure of exp(t)
    if (!(std::fabs(t) < 50)) throw Fail("exp range");
    I r = I(t) * I(1.0 / 1024);                               // exact scaling by 2^-10
    I s(1.0), p(1.0);
    for (int k = 1; k <= 9; k++) { p = p * r / I((double)k); s += p; }
    double q = mag(r); (void)q;                               // |r| < 0.05: tail < 2 |p r| / 10
    s += sym(mag(p * r));
    for (int k = 0; k < 10; k++) s = s * s;
    return s; };
  return mk(pt(x.lo()).lo(), pt(x.hi()).hi()); }

const int D = 6, K = 12;
typedef std::array<I, D> V6;
typedef std::array<V6, D> M6;
typedef std::array<I, K + 2> Ser;

static M6 ident() { M6 A; for (int i = 0; i < D; i++) A[i][i] = I(1.0); return A; }
static M6 mul(const M6& A, const M6& B) { M6 C; for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) { I s; for (int k = 0; k < D; k++) s += A[i][k] * B[k][j]; C[i][j] = s; } return C; }
static V6 mul(const M6& A, const V6& x) { V6 y; for (int i = 0; i < D; i++) { I s; for (int k = 0; k < D; k++) s += A[i][k] * x[k]; y[i] = s; } return y; }
static M6 midm(const M6& A) { M6 C; for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) C[i][j] = I(midp(A[i][j])); return C; }
static M6 sub(const M6& A, const M6& B) { M6 C; for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) C[i][j] = A[i][j] - B[i][j]; return C; }

// ---------------------------------------------------------------- model
static I pa[3], pb[3], pc[3], pk[3], pg[3], pe[3], pm[3][3];
static bool nz[3][3], useE[3], useR[3][3];                    // sparsity

static V6 rhs(const V6& z) {
  I E[3], R[3][3]; V6 f;
  for (int j = 0; j < 3; j++) if (useE[j]) E[j] = expi(z[3 + j]);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) R[i][j] = expi(z[3 + j] - z[3 + i]);
  for (int i = 0; i < 3; i++) {
    I M, L; for (int j = 0; j < 3; j++) if (nz[i][j]) { M += pm[i][j] * E[j]; L += pm[i][j] * (i == j ? I(1.0) : R[i][j]); }
    f[i] = pa[i] - (pc[i] + M) * z[i]; f[3 + i] = pk[i] * z[i] * L - pe[i];
    if (i) { f[i] += pb[i] * z[i - 1]; f[3 + i] += pg[i] * R[i][i - 1]; } }
  return f; }

static M6 jac(const V6& z) {
  I E[3], R[3][3]; M6 J;
  for (int j = 0; j < 3; j++) if (useE[j]) E[j] = expi(z[3 + j]);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) R[i][j] = expi(z[3 + j] - z[3 + i]);
  for (int i = 0; i < 3; i++) {
    J[i][i] = -pc[i];
    for (int j = 0; j < 3; j++) if (nz[i][j]) {
      J[i][i] = J[i][i] - pm[i][j] * E[j];
      J[i][3 + j] = J[i][3 + j] - z[i] * pm[i][j] * E[j];
      I r = pk[i] * pm[i][j] * (i == j ? I(1.0) : R[i][j]);
      J[3 + i][i] += r;
      if (i != j) { J[3 + i][3 + j] += r * z[i]; J[3 + i][3 + i] = J[3 + i][3 + i] - r * z[i]; } }
    if (i) { J[i][i - 1] = pb[i]; I r = pg[i] * R[i][i - 1]; J[3 + i][2 + i] += r; J[3 + i][3 + i] = J[3 + i][3 + i] - r; } }
  return J; }

struct Tay { Ser x[6], E[3], R[3][3], M[3], L[3]; };           // Taylor data of a solution
static inline I conv(const Ser& a, const Ser& b, int k) { I s; for (int l = 0; l <= k; l++) s += a[l] * b[k - l]; return s; }

static void taylor(const V6& z, int N, Tay& T) {               // coefficients 0..N
  static thread_local I iv[K + 3]; for (int k = 1; k <= N; k++) iv[k] = inv(I((double)k));
  for (int i = 0; i < 6; i++) T.x[i][0] = z[i];
  for (int j = 0; j < 3; j++) if (useE[j]) T.E[j][0] = expi(z[3 + j]);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) T.R[i][j][0] = expi(z[3 + j] - z[3 + i]);
  for (int k = 0; k < N; k++) {
    if (k > 0) {                                              // W = exp(q): k W_k = sum_j j q_j W_{k-j}
      for (int j = 0; j < 3; j++) if (useE[j]) { I s; for (int l = 1; l <= k; l++) s += I((double)l) * T.x[3 + j][l] * T.E[j][k - l]; T.E[j][k] = s * iv[k]; }
      for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) { I s; for (int l = 1; l <= k; l++) s += I((double)l) * (T.x[3 + j][l] - T.x[3 + i][l]) * T.R[i][j][k - l]; T.R[i][j][k] = s * iv[k]; } }
    for (int i = 0; i < 3; i++) {
      I M, L; for (int j = 0; j < 3; j++) if (nz[i][j]) { M += pm[i][j] * T.E[j][k]; if (i == j) { if (k == 0) L += pm[i][j]; } else L += pm[i][j] * T.R[i][j][k]; }
      T.M[i][k] = M; T.L[i][k] = L; }
    for (int i = 0; i < 3; i++) {
      I s = -conv(T.x[i], T.M[i], k) - pc[i] * T.x[i][k], t = pk[i] * conv(T.x[i], T.L[i], k);
      if (k == 0) { s += pa[i]; t = t - pe[i]; }
      if (i) { s += pb[i] * T.x[i - 1][k]; t += pg[i] * T.R[i][i - 1][k]; }
      T.x[i][k + 1] = s * iv[k + 1]; T.x[3 + i][k + 1] = t * iv[k + 1]; } } }

static void taylorVar(const Tay& T, const V6& c, int N, Ser* d) { // one column of V' = Df V
  for (int i = 0; i < 6; i++) d[i][0] = c[i];
  Ser dE[3], dR[3][3], q, dM[3], dL[3];
  for (int k = 0; k < N; k++) {
    I r = inv(I((double)(k + 1)));
    for (int j = 0; j < 3; j++) if (useE[j]) dE[j][k] = conv(T.E[j], d[3 + j], k);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) { I s; for (int l = 0; l <= k; l++) s += T.R[i][j][k - l] * (d[3 + j][l] - d[3 + i][l]); dR[i][j][k] = s; }
    for (int i = 0; i < 3; i++) {
      I M, L; for (int j = 0; j < 3; j++) if (nz[i][j]) { M += pm[i][j] * dE[j][k]; if (i != j) L += pm[i][j] * dR[i][j][k]; }
      dM[i][k] = M; dL[i][k] = L;
      I s = -conv(d[i], T.M[i], k) - conv(T.x[i], dM[i], k) - pc[i] * d[i][k];
      I t = pk[i] * (conv(d[i], T.L[i], k) + conv(T.x[i], dL[i], k));
      if (i) { s += pb[i] * d[i - 1][k]; t += pg[i] * dR[i][i - 1][k]; }
      d[i][k + 1] = s * r; d[3 + i][k + 1] = t * r; } } }

// ---------------------------------------------------------------- one step
static V6 apriori(const V6& z, I T) {                          // Picard: phi_t(z) in result for t in T, 0 in T
  V6 f = rhs(z), B; for (int i = 0; i < D; i++) B[i] = z[i] + T * f[i];
  for (int it = 0; it < 40; it++) {
    V6 G, N; double w = 0; for (auto& x : B) w = max(w, wid(x));
    for (int i = 0; i < D; i++) { G[i] = B[i] + sym(0.05 * wid(B[i]) + 0.02 * w + 1e-13); if (!(wid(G[i]) < 3)) throw Fail("a priori"); }
    f = rhs(G); bool ok = true;
    for (int i = 0; i < D; i++) { N[i] = z[i] + T * f[i]; ok = ok && inside(N[i], G[i]); }
    if (ok) return N;
    for (int i = 0; i < D; i++) B[i] = N[i]; }
  throw Fail("a priori"); }

static double norm(const M6& A) { double r = 0; for (int i = 0; i < D; i++) { double s = 0; for (int j = 0; j < D; j++) s += mag(A[i][j]); r = max(r, s); } return r; }
static double growth(const V6& B, I T) { return (expi(I(norm(jac(B))) * I(mag(T))) - I(1.0)).hi(); } // |Dphi_t - Id| entries

static V6 flowPoint(const V6& z, I h) {
  V6 B = apriori(z, mk(0, h.hi())), y; Tay T, U; taylor(z, K, T); taylor(B, K + 1, U);
  for (int i = 0; i < D; i++) { I s = U.x[i][K + 1]; for (int k = K; k >= 0; k--) s = s * h + T.x[i][k]; y[i] = s; }
  return y; }
static M6 flowJac(const V6& z, I h) {
  V6 B = apriori(z, mk(0, h.hi())); double e = growth(B, h); Tay T, U; taylor(z, K, T); taylor(B, K + 1, U);
  M6 A; for (int j = 0; j < D; j++) {
    V6 c, C; c[j] = I(1.0); for (int i = 0; i < D; i++) C[i] = c[i] + sym(e);
    Ser d[6], r[6]; taylorVar(T, c, K, d); taylorVar(U, C, K + 1, r);
    for (int i = 0; i < D; i++) { I s = r[i][K + 1]; for (int k = K; k >= 0; k--) s = s * h + d[i][k]; A[i][j] = s; } }
  return A; }

// ---------------------------------------------------------------- frames
static M6 orth(const M6& F, const std::array<double, D>& w) {   // approximate QR, floats, columns sorted
  double a[D][D]; int o[D]; double len[D];
  for (int j = 0; j < D; j++) { o[j] = j; double s = 0; for (int i = 0; i < D; i++) { double x = midp(F[i][j]); s += x * x; } len[j] = std::sqrt(s) * w[j]; }
  std::sort(o, o + D, [&](int x, int y) { return len[x] > len[y]; });
  int got = 0;
  auto add = [&](std::array<double, D> v) { double n0 = 0; for (double x : v) n0 += x * x; if (!(n0 > 0)) return; n0 = std::sqrt(n0);
    for (int rep = 0; rep < 3; rep++) for (int k = 0; k < got; k++) { double s = 0; for (int i = 0; i < D; i++) s += a[i][k] * v[i]; for (int i = 0; i < D; i++) v[i] -= s * a[i][k]; }
    double n = 0; for (double x : v) n += x * x; n = std::sqrt(n); if (!(n > 1e-9 * n0)) return;
    for (int i = 0; i < D; i++) a[i][got] = v[i] / n; got++; };
  for (int j = 0; j < D && got < D; j++) { std::array<double, D> v; for (int i = 0; i < D; i++) v[i] = midp(F[i][o[j]]); add(v); }
  for (int j = 0; j < D && got < D; j++) { std::array<double, D> v{}; v[j] = 1; add(v); }
  if (got < D) throw Fail("frame");
  M6 Q; for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) Q[i][j] = I(a[i][j]); return Q; }
static M6 invOrth(const M6& B) {                               // B^-1 = B^T (Id - E)^-1, E = Id - B B^T
  M6 T; for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) T[i][j] = B[j][i];
  double e = norm(sub(ident(), mul(B, T))); if (!(e < 0.1)) throw Fail("frame");
  double q = (I(e) / (I(1.0) - I(e))).hi(); M6 G = ident(); for (auto& r : G) for (auto& x : r) x += sym(q);
  return mul(T, G); }

struct Set {                                                   // m + C r0 + B r, optionally Dphi = Vm + W Vr
  V6 m, R0, R; M6 C, B; I time; bool var = false;   // time: elapsed so far
  M6 Vm, W, Vr;
  V6 box() const { V6 a = mul(C, R0), b = mul(B, R), x; for (int i = 0; i < D; i++) x[i] = m[i] + a[i] + b[i]; return x; }
  void step(I h) {
    M6 A = flowJac(box(), h); V6 z = flowPoint(m, h), m1; for (int i = 0; i < D; i++) m1[i] = I(midp(z[i]));
    M6 AC = mul(A, C), C1 = midm(AC); V6 d = mul(sub(AC, C1), R0); for (int i = 0; i < D; i++) d[i] += z[i] - m1[i];
    M6 AB = mul(A, B); std::array<double, D> w; for (int i = 0; i < D; i++) w[i] = mag(R[i]);
    M6 B1 = orth(AB, w), Bi = invOrth(B1); V6 p = mul(mul(Bi, AB), R), q = mul(Bi, d); for (int i = 0; i < D; i++) R[i] = p[i] + q[i];
    m = m1; C = C1; B = B1;
    if (var) { M6 AV = mul(A, Vm), V1 = midm(AV), AW = mul(A, W); for (int i = 0; i < D; i++) { w[i] = 0; for (int j = 0; j < D; j++) w[i] += mag(Vr[i][j]); }
      M6 W1 = orth(AW, w), Wi = invOrth(W1), X = mul(mul(Wi, AW), Vr), Y = mul(Wi, sub(AV, V1));
      for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) Vr[i][j] = X[i][j] + Y[i][j]; Vm = V1; W = W1; } }
  void startVar() { var = true; Vm = ident(); W = ident(); Vr = M6(); }
  M6 V() const { M6 X = mul(W, Vr); for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) X[i][j] += Vm[i][j]; return X; }
  void propagate(double t) {                                   // total time need not be exact: the section fixes it
    double left = t;
    while (left > 0) { V6 X = box(); for (auto& x : X) if (!sane(x) || wid(x) > 1.0) throw Fail("too wide");
      double h = 0.6 / norm(jac(X)); if (1.3 * h > left) h = left;
      for (int tr = 0;; tr++) { try { step(I(h)); time += I(h); break; } catch (Fail&) { if (tr > 6) throw; h *= 0.5; } }
      left -= h; } }
  // Points of the set are moved along the flow to {v_3 = 0}; with v_3 as time, dz/dv_3 = f/f_6.
  // Result: z' = z + rho (0 - v_3), rho in the returned box; S encloses all points on the way.
  V6 toSection(V6& S, I& T) const {
    V6 X = box(); double g = mag(X[5]); I f6 = rhs(X)[5]; if (!(f6.lo() > 0)) throw Fail("not transversal");
    double tau = 1.2 * g / f6.lo() + 1e-15;
    for (int it = 0; it < 30; it++) { T = sym(tau); S = apriori(X, T); V6 f = rhs(S); if (!(f[5].lo() > 0)) throw Fail("not transversal");
      if ((I(f[5].lo()) * I(tau)).lo() > g) { V6 r; for (int i = 0; i < 5; i++) r[i] = f[i] / f[5]; r[5] = I(1.0); return r; }
      tau *= 1.3; }
    throw Fail("crossing time"); }
};

// ---------------------------------------------------------------- coordinates on the section
static const int IDX[4] = {0, 1, 3, 4}; static const int DEG = 7;
static I ell[6], cpol[4][DEG + 1]; static double UA, UB, DEL, RR[4];     // coordinates are exact doubles
static const double EQ[6] = {1, 1, 1, 0, 0, 0};
static I pol(int n, I u, int der) { I r; for (int k = DEG; k >= der; k--) { double f = 1; for (int q = 0; q < der; q++) f *= (k - q); r = r * u + cpol[n][k] * I(f); } return r; }

// Part of N with u in [ua,ub]; parameters r0 = (u - um, w_1, w_2, w_3, w_4). `lin`: linear tube at u = 1.
static Set tube(double ua, double ub, bool lin, double& um) {
  Set S; um = 0.5 * (ua + ub); I d = mk(ua, ub) - I(um); I c0[4], c1[4], q[4];
  for (int n = 0; n < 4; n++) {
    if (lin) { c1[n] = pol(n, I(1.0), 1); c0[n] = pol(n, I(1.0), 0) + c1[n] * (I(um) - I(1.0)); double e = max(ub - 1, 1 - ua); (void)e; q[n] = I(); }
    else { c0[n] = pol(n, I(um), 0); c1[n] = pol(n, I(um), 1); q[n] = pol(n, mk(ua, ub), 2) * d * d * I(0.5); } }
  V6 m, err; M6 C;
  for (int n = 0; n < 4; n++) { int i = IDX[n]; m[i] = c0[n]; C[i][0] = c1[n]; C[i][n + 1] = I(1.0); err[i] = q[n]; }
  I a = I(um), b(1.0), e; for (int n = 0; n < 4; n++) { int i = IDX[n]; a = a - ell[i] * (c0[n] - I(EQ[i])); b = b - ell[i] * c1[n]; e = e - ell[i] * q[n]; C[2][n + 1] = -(ell[i] / ell[2]); }
  m[2] = I(1.0) + a / ell[2]; C[2][0] = b / ell[2]; err[2] = e / ell[2]; m[5] = I();
  S.R0[0] = d; for (int n = 0; n < 4; n++) { double r = RR[n]; if (lin) r += mag(pol(n, mk(1 - DEL, 1 + DEL), 2) * I(DEL) * I(DEL) * I(0.5)); S.R0[n + 1] = sym(r); }
  S.C = midm(C); for (int i = 0; i < D; i++) S.m[i] = I(midp(m[i]));
  V6 x = mul(sub(C, S.C), S.R0); for (int i = 0; i < D; i++) S.R[i] = err[i] + x[i] + m[i] - S.m[i];
  S.B = ident(); return S; }

// ---------------------------------------------------------------- a plain float guess of the return time
static double guess(const V6& c, double skip) {
  double z[6]; for (int i = 0; i < 6; i++) z[i] = midp(c[i]);
  auto f = [&](const double* z, double* r) { for (int i = 0; i < 3; i++) { double M = 0, L = 0; for (int j = 0; j < 3; j++) if (nz[i][j]) { double m = midp(pm[i][j]); M += m * std::exp(z[3 + j]); L += m * std::exp(z[3 + j] - z[3 + i]); }
      r[i] = midp(pa[i]) - (midp(pc[i]) + M) * z[i] + (i ? midp(pb[i]) * z[i - 1] : 0); r[3 + i] = midp(pk[i]) * z[i] * L - midp(pe[i]) + (i ? midp(pg[i]) * std::exp(z[2 + i] - z[3 + i]) : 0); } };
  auto rk = [&](const double* z, double h, double* y) { double a[6], b[6], c[6], d[6], t[6]; f(z, a); for (int i = 0; i < 6; i++) t[i] = z[i] + h / 2 * a[i]; f(t, b); for (int i = 0; i < 6; i++) t[i] = z[i] + h / 2 * b[i]; f(t, c); for (int i = 0; i < 6; i++) t[i] = z[i] + h * c[i]; f(t, d); for (int i = 0; i < 6; i++) y[i] = z[i] + h / 6 * (a[i] + 2 * b[i] + 2 * c[i] + d[i]); };
  double t = 0, h = 5e-4, y[6];
  while (t < 3) { rk(z, h, y); if (t > skip && z[5] < 0 && y[5] >= 0) { double lo = 0, hi = h, q[6]; for (int k = 0; k < 40; k++) { double m = (lo + hi) / 2; rk(z, m, q); (q[5] < 0 ? lo : hi) = m; } return t + lo; }
    for (int i = 0; i < 6; i++) z[i] = y[i]; t += h; }
  throw Fail("no crossing"); }


// ---------------------------------------------------------------- Taylor models
// Polynomials of total degree <= DG in s in [-1,1]^NV with interval coefficients, plus a
// remainder bound r: the model stands for all functions p(s) + e(s), |e(s)| <= r.
static int NV = 5, DG = 4, NC = 0;
static std::vector<std::array<int, 6>> MON; static std::vector<int> MDEG, PI, PJ, PK; static std::vector<int> LIN;
static void setupPoly(int nv, int dg) {
  NV = nv; DG = dg; MON.clear(); MDEG.clear(); PI.clear(); PJ.clear(); PK.clear(); LIN.assign(nv, 0);
  for (int d = 0; d <= dg; d++) { std::array<int, 6> e{}; std::vector<std::array<int, 6>> out;
    auto rec = [&](auto&& self, int v, int left) -> void { if (v == nv - 1) { e[v] = left; out.push_back(e); return; } for (int q = left; q >= 0; q--) { e[v] = q; self(self, v + 1, left - q); } };
    rec(rec, 0, d); for (auto& x : out) { MON.push_back(x); MDEG.push_back(d); } }
  NC = MON.size();
  auto find = [&](const std::array<int, 6>& e) { for (int i = 0; i < NC; i++) if (MON[i] == e) return i; return -1; };
  for (int i = 0; i < NC; i++) { if (MDEG[i] == 1) for (int v = 0; v < nv; v++) if (MON[i][v]) LIN[v] = i;
    for (int j = 0; j < NC; j++) if (MDEG[i] + MDEG[j] <= dg) { auto e = MON[i]; for (int v = 0; v < 6; v++) e[v] += MON[j][v]; PI.push_back(i); PJ.push_back(j); PK.push_back(find(e)); } } }

struct TM {
  std::vector<I> c; double r = 0; std::array<double, 8> nd{};  // nd[d] >= sum of |coefficients| of degree d
  TM() : c(NC) {}
  explicit TM(I a) : c(NC) { c[0] = a; fin(); }
  void fin() { nd.fill(0); for (int i = 0; i < NC; i++) nd[MDEG[i]] += mag(c[i]); }
  double size() const { double s = r; for (double x : nd) s += x; return s; }        // bound of |model|
  I range() const { double s = r; for (int d = 1; d <= DG; d++) s += nd[d]; return c[0] + sym(s); } };
static void addmul(TM& o, const TM& a, const TM& b) {          // o += a b  (call fin() afterwards)
  const I *x = a.c.data(), *y = b.c.data(); I* z = o.c.data(); const int n = PI.size(), *p = PI.data(), *q = PJ.data(), *k = PK.data();
  for (int t = 0; t < n; t++) z[k[t]] += x[p[t]] * y[q[t]];
  double s = 0, na = 0, nb = 0; for (int i = 0; i <= DG; i++) { na += a.nd[i]; nb += b.nd[i]; for (int j = DG + 1 - i; j <= DG; j++) s += a.nd[i] * b.nd[j]; }
  o.r += s + na * b.r + nb * a.r + a.r * b.r; }
static void addsc(TM& o, const TM& a, I f) { for (int i = 0; i < NC; i++) o.c[i] += a.c[i] * f; o.r += a.r * mag(f); }
static TM operator*(const TM& a, const TM& b) { TM o; addmul(o, a, b); o.fin(); return o; }
static TM operator*(const TM& a, I f) { TM o; addsc(o, a, f); o.fin(); return o; }
static TM operator+(const TM& a, const TM& b) { TM o = a; addsc(o, b, I(1.0)); o.fin(); return o; }
static TM operator-(const TM& a, const TM& b) { TM o = a; addsc(o, b, I(-1.0)); o.fin(); return o; }
static TM var(int v, I f) { TM o; o.c[LIN[v]] = f; o.fin(); return o; }
static TM expm(const TM& q) {                                  // exp(c0) sum p^m / m!, p = q - c0
  TM p = q; I c0 = p.c[0]; p.c[0] = I(); p.fin(); double t = p.size(); if (!(t < 0.9)) throw Fail("too wide");
  const int N = 12; TM o(I(1.0)); for (int m = N; m >= 1; m--) { o = (o * p) * inv(I((double)m)); o.c[0] += I(1.0); o.fin(); }
  double tail = 1; for (int m = 1; m <= N + 1; m++) tail = tail * t * inv(I((double)m)).hi();
  o.r += tail * (I(1.0) / (I(1.0) - I(t))).hi(); return o * expi(c0); }

typedef std::array<TM, 6> TV;
static void taylorTM(const TV& z, std::vector<TV>& X) {        // same recurrences as taylor()
  X.assign(K + 1, TV()); X[0] = z; std::vector<std::array<TM, 3>> E(K), M(K), L(K); std::vector<std::array<std::array<TM, 3>, 3>> R(K);
  for (int k = 0; k < K; k++) { I iv = inv(I((double)max(k, 1)));
    for (int j = 0; j < 3; j++) if (useE[j]) { if (k == 0) E[0][j] = expm(z[3 + j]); else { TM s; for (int l = 1; l <= k; l++) { TM q = X[l][3 + j] * (I((double)l) * iv); addmul(s, q, E[k - l][j]); } s.fin(); E[k][j] = s; } }
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (useR[i][j]) { if (k == 0) R[0][i][j] = expm(z[3 + j] - z[3 + i]); else { TM s; for (int l = 1; l <= k; l++) { TM q = (X[l][3 + j] - X[l][3 + i]) * (I((double)l) * iv); addmul(s, q, R[k - l][i][j]); } s.fin(); R[k][i][j] = s; } }
    I r = inv(I((double)(k + 1)));
    for (int i = 0; i < 3; i++) { TM m, l;
      for (int j = 0; j < 3; j++) if (nz[i][j]) { addsc(m, E[k][j], pm[i][j]); if (i != j) addsc(l, R[k][i][j], pm[i][j]); else if (k == 0) l.c[0] += pm[i][j]; }
      m.fin(); l.fin(); M[k][i] = m; L[k][i] = l; }
    for (int i = 0; i < 3; i++) { TM s, t, p, q; for (int l = 0; l <= k; l++) { addmul(p, X[l][i], M[k - l][i]); addmul(q, X[l][i], L[k - l][i]); }
      addsc(s, p, -r); addsc(s, X[k][i], -(pc[i] * r)); addsc(t, q, pk[i] * r);
      if (k == 0) { s.c[0] += pa[i]; t.c[0] = t.c[0] - pe[i]; }
      if (i) { addsc(s, X[k][i - 1], pb[i] * r); addsc(t, R[k][i][i - 1], pg[i] * r); }
      s.fin(); t.fin(); X[k + 1][i] = s; X[k + 1][3 + i] = t; } } }

struct TSet {                                                  // p(s) + B r
  TV p; V6 R; M6 B = ident(); I time;
  V6 prange() const { V6 x; for (int i = 0; i < D; i++) x[i] = p[i].range(); return x; }
  V6 box() const { V6 x = prange(), b = mul(B, R); for (int i = 0; i < D; i++) x[i] += b[i]; return x; }
  void absorb(V6 d) { M6 Bi = invOrth(B); V6 q = mul(Bi, d); for (int i = 0; i < D; i++) R[i] += q[i]; }
  static V6 split(TV& z) { V6 d; for (int i = 0; i < D; i++) { double s = z[i].r; for (auto& c : z[i].c) { double m = midp(c); s += mag(c - I(m)); c = I(m); } z[i].r = 0; z[i].fin(); d[i] = sym(s); } return d; }
  void step(const TM& h) {                                     // each point flows for its own time h(s) > 0
    I hr = h.range(); if (!(hr.lo() > 0)) throw Fail("time");
    M6 A = flowJac(box(), hr); V6 P0 = prange(), Bx = apriori(P0, mk(0, hr.hi())); Tay U; taylor(Bx, K + 1, U);
    std::vector<TV> X; taylorTM(p, X); TV z = X[K]; for (int k = K - 1; k >= 0; k--) for (int i = 0; i < D; i++) z[i] = z[i] * h + X[k][i];
    I hp(1.0); for (int k = 0; k <= K; k++) hp = hp * hr;
    V6 d = split(z); for (int i = 0; i < D; i++) d[i] += U.x[i][K + 1] * hp;
    M6 AB = mul(A, B); std::array<double, D> w; for (int i = 0; i < D; i++) w[i] = mag(R[i]);
    M6 B1 = orth(AB, w), Bi = invOrth(B1); V6 a = mul(mul(Bi, AB), R), q = mul(Bi, d); for (int i = 0; i < D; i++) R[i] = a[i] + q[i];
    B = B1; p = z; }
  void propagate(double t, const TM& th) {                     // total time t (1 + th(s)), up to rounding of t
    double left = t; TM one = th; one.c[0] += I(1.0); one.fin();
    while (left > 0) { V6 X = box(); for (auto& x : X) if (!sane(x) || wid(x) > 1.2) throw Fail("too wide");
      double h = HS / norm(jac(X)); if (1.3 * h > left) h = left;
      for (int tr = 0;; tr++) { try { TM hs = one * I(h); step(hs); time += hs.range(); break; } catch (Fail&) { if (tr > 6) throw; h *= 0.5; } }
      left -= h; } }
  static double HS;
  // On the section: z' = z - rho v_3 with rho in hull f/f_6 along the way (see Set::toSection).
  TV section() const {
    V6 X = box(); for (auto& x : X) if (!sane(x)) throw Fail("not finite"); double g = mag(X[5]); I f6 = rhs(X)[5]; if (!(f6.lo() > 0)) throw Fail("not transversal"); V6 rho; bool ok = false;
    double tau = 1.2 * g / f6.lo() + 1e-15;
    for (int it = 0; it < 30 && !ok; it++) { V6 W = apriori(X, sym(tau)), f = rhs(W); if (!(f[5].lo() > 0)) throw Fail("not transversal");
      if ((I(f[5].lo()) * I(tau)).lo() > g) { ok = true; for (int i = 0; i < 5; i++) rho[i] = f[i] / f[5]; } tau *= 1.3; }
    if (!ok) throw Fail("crossing time");
    TV z; for (int i = 0; i < 5; i++) { I r0(midp(rho[i])); z[i] = p[i] - p[5] * r0; I e; for (int j = 0; j < D; j++) e += (B[i][j] - r0 * B[5][j]) * R[j]; e += (rho[i] - r0) * sym(g); z[i].r += mag(e); }
    return z; } };
double TSet::HS = 0.6;

static TM polTM(int n, const TM& u) { TM r; for (int k = DEG; k >= 0; k--) { r = r * u; r.c[0] += cpol[n][k]; r.fin(); } return r; }
static TM fitTime(const TV& p, double skip, double& t0) {      // float guess of the return time, as t0 (1 + th(s))
  auto at = [&](const std::vector<double>& s) { V6 z; for (int i = 0; i < D; i++) { double v = 0; for (int m = 0; m < NC; m++) { double q = midp(p[i].c[m]); for (int a = 0; a < NV; a++) for (int e = 0; e < MON[m][a]; e++) q *= s[a]; v += q; } z[i] = I(v); } return guess(z, skip); };
  std::vector<double> s(NV, 0.0); t0 = at(s); TM th; std::vector<double> g(NV), up(NV), dn(NV);
  for (int a = 0; a < NV; a++) { s[a] = 1; up[a] = at(s); s[a] = -1; dn[a] = at(s); s[a] = 0; }
  for (int m = 0; m < NC; m++) { if (MDEG[m] == 1) { for (int a = 0; a < NV; a++) if (MON[m][a]) th.c[m] = I((up[a] - dn[a]) / 2 / t0); }
    if (MDEG[m] == 2) { int a = -1, b = -1; for (int v = 0; v < NV; v++) for (int e = 0; e < MON[m][v]; e++) (a < 0 ? a : b) = v;
      if (a == b) th.c[m] = I((up[a] + dn[a] - 2 * t0) / 2 / t0); else { s[a] = s[b] = 1; double x = at(s); s[a] = s[b] = 0; th.c[m] = I((x - up[a] - up[b] + t0) / t0); } } }
  // mixed terms: x = t0 + (up_a - t0) + (up_b - t0) + c_ab
  th.fin(); return th; }

// Which return is it? On each piece v_3 is shown to increase strictly on a window of times around
// the end time. If the crossing times of all pieces lie in the intersection of all windows, every
// start has exactly one crossing there, so the pieces together define one single map.
const double WIN = 1e-4;
static I crossing(const V6& X, I time, I* window) {             // times of all crossings of the set
  I f6 = rhs(apriori(X, sym(WIN)))[5]; if (!(f6.lo() > 0)) throw Fail("window");
  double t = (I(mag(X[5])) / I(f6.lo())).hi(); if (!(t < WIN)) throw Fail("window");
  if (window) { window->n = -(time - I(WIN)).hi(); window->h = (time + I(WIN)).lo(); }  // inside the window of every member
  return time + sym(t); }

struct Img { I u, w[4], du; };
static Img imageTM(const TSet& S, double um, double ur) {       // start had u = um + ur s_0
  TV z = S.section(); TM u; for (int i = 0; i < 5; i++) addsc(u, z[i], ell[i]); for (int i = 0; i < 5; i++) u.c[0] = u.c[0] - ell[i] * I(EQ[i]); u.fin();
  Img o; o.u = u.range(); TM d = u; d.c[0] = d.c[0] - I(um); d.c[LIN[0]] = d.c[LIN[0]] - I(ur); d.fin(); o.du = d.range();
  for (int n = 0; n < 4; n++) o.w[n] = (z[IDX[n]] - polTM(n, u)).range();
  return o; }
static double RO[4];                                            // half-widths required of the image
static bool inTube(const Img& o) { bool ok = o.u.lo() > UA && o.u.hi() < UB; for (int n = 0; n < 4; n++) ok = ok && mag(o.w[n]) < RO[n]; return ok; }

// ---------------------------------------------------------------- jobs
struct Stat { std::mutex mu; long pieces = 0, bad = 0; double wmax[4] = {0, 0, 0, 0}; double umin = 9, umax = -9, drift = 9, kappa = 0; std::string why;
  double hlo = 9, hhi = -9, wlo = -9, whi = 9;                  // crossing times, common window
  void when(I h) { std::lock_guard<std::mutex> g(mu); hlo = min(hlo, h.lo()); hhi = max(hhi, h.hi()); }
  void good(const Img& o, double dr) { std::lock_guard<std::mutex> g(mu); pieces++; for (int n = 0; n < 4; n++) wmax[n] = max(wmax[n], mag(o.w[n])); umin = min(umin, o.u.lo()); umax = max(umax, o.u.hi()); drift = min(drift, dr); } };
static std::string tell(const Img& o) { char t[200]; snprintf(t, 200, "u' [%.5f,%.5f] du [%.1e,%.1e] w' %.1e %.1e %.1e %.1e", o.u.lo(), o.u.hi(), o.du.lo(), o.du.hi(), mag(o.w[0]), mag(o.w[1]), mag(o.w[2]), mag(o.w[3])); return t; }

static void tubePiece(double ua, double ub, int depth, Stat& st) {
  std::string why;
  try { const double um = 0.5 * (ua + ub), ur = max((I(ub) - I(um)).hi(), (I(um) - I(ua)).hi()); TSet S; TM u = var(0, I(ur)); u.c[0] = I(um); u.fin();
    TM q = u; for (int n = 0; n < 4; n++) { int i = IDX[n]; S.p[i] = polTM(n, u) + var(n + 1, I(RR[n])); addsc(q, S.p[i], -ell[i]); q.c[0] += ell[i] * I(EQ[i]); }
    q.fin(); S.p[2] = q * inv(ell[2]); S.p[2].c[0] += I(1.0); S.p[2].fin(); S.p[5] = TM(); V6 d = TSet::split(S.p); S.R = d;
    double t0; TM th = fitTime(S.p, 0.02, t0); S.propagate(t0, th); Img o = imageTM(S, um, ur); bool ok = inTube(o); double dr = 9; if (!ok) why = "not in tube ";
    if (DEL > 0) { if (ub <= 1 - DEL) { dr = o.du.lo(); if (!(dr > 0 && o.u.hi() < 1 + DEL)) { ok = false; why = "drift "; } }
      else if (ua >= 1 + DEL) { dr = -o.du.hi(); if (!(dr > 0 && o.u.lo() > 1 - DEL)) { ok = false; why = "drift "; } }
      else if (!(o.u.lo() > 1 - DEL && o.u.hi() < 1 + DEL)) { ok = false; why = "centre "; } }
    if (std::getenv("PRINT")) { printf("exact %.17e %.17e", o.u.lo(), o.u.hi()); for (int n = 0; n < 4; n++) printf(" %.17e %.17e", o.w[n].lo(), o.w[n].hi()); puts(""); }
    if (ok && DEL > 0 && ub > 1 - DEL && ua < 1 + DEL && std::getenv("WINDOW")) st.when(crossing(S.box(), S.time, nullptr));
    if (ok) { st.good(o, dr); return; } why += tell(o);
  } catch (Fail& e) { why = e.what(); }
  if (depth == 0) { std::lock_guard<std::mutex> g(st.mu); st.bad++; st.why = why + " at u = " + std::to_string(ua); return; }
  double m = 0.5 * (ua + ub); tubePiece(ua, m, depth - 1, st); tubePiece(m, ub, depth - 1, st); }

static void dpPiece(double ua, double ub, const double* sc, Stat& st) {  // contraction factor of DP near u = 1
  try { double um; Set S = tube(ua, ub, true, um); S.startVar(); S.propagate(guess(S.m, 0.02)); V6 sw; I T; S.toSection(sw, T); I win, hit = crossing(S.box(), S.time, &win);
    M6 V = S.V(), G = ident(); double e = growth(sw, T); for (auto& r : G) for (auto& x : r) x += sym(e); V = mul(G, V);
    V6 f = rhs(sw); M6 P; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) P[i][j] = V[i][j] - f[i] / f[5] * V[5][j];
    // local coordinates (u, w): z = E + X (u, w); X is column 0 = curve direction, columns n+1 = unit w_n
    I X[5][5], Y[5][5], c1[4], b(1.0);
    for (int n = 0; n < 4; n++) { c1[n] = pol(n, I(1.0), 1); int i = IDX[n]; X[i][0] = c1[n]; X[i][n + 1] = I(1.0); b = b - ell[i] * c1[n]; X[2][n + 1] = -(ell[i] / ell[2]); }
    X[2][0] = b / ell[2];
    for (int j = 0; j < 5; j++) Y[0][j] = ell[j];
    for (int n = 0; n < 4; n++) for (int j = 0; j < 5; j++) Y[n + 1][j] = (IDX[n] == j ? I(1.0) : I()) - c1[n] * ell[j];
    double kap = 0;
    for (int i = 0; i < 5; i++) { double s = 0; for (int j = 0; j < 5; j++) { I q; for (int a = 0; a < 5; a++) for (int b2 = 0; b2 < 5; b2++) q += Y[i][a] * P[a][b2] * X[b2][j]; s += (I(mag(q)) * I(sc[j]) / I(sc[i])).hi(); } kap = max(kap, s); }
    std::lock_guard<std::mutex> g(st.mu); st.pieces++; st.kappa = max(st.kappa, kap); st.hlo = min(st.hlo, hit.lo()); st.hhi = max(st.hhi, hit.hi()); st.wlo = max(st.wlo, win.lo()); st.whi = min(st.whi, win.hi());
  } catch (Fail& e) { std::lock_guard<std::mutex> g(st.mu); st.bad++; st.why = e.what(); } }

struct Box { double lo[6], hi[6]; };
static const double SPL[6] = {1, 1, 1, 0.5, 0.5, 1};
static void boxPiece(const Box& b, int depth, Stat& st) {
  std::string why;
  try { TSet S; for (int i = 0; i < 6; i++) { double m = 0.5 * (b.lo[i] + b.hi[i]); S.p[i] = var(i, I(max((I(b.hi[i]) - I(m)).hi(), (I(m) - I(b.lo[i])).hi()))); S.p[i].c[0] = I(m); S.p[i].fin(); }
    double t0; TM th = fitTime(S.p, 0.05, t0); S.propagate(t0, th); Img o = imageTM(S, 0, 0); if (inTube(o)) { st.good(o, 9); return; } why = tell(o);
  } catch (Fail& e) { why = e.what(); }
  if (depth == 0) { std::lock_guard<std::mutex> g(st.mu); st.bad++; st.why = why; return; }
  int k = 0; for (int i = 1; i < 6; i++) if ((b.hi[i] - b.lo[i]) * SPL[i] > (b.hi[k] - b.lo[k]) * SPL[k]) k = i;
  double m = 0.5 * (b.lo[k] + b.hi[k]); Box p = b, q = b; p.hi[k] = m; q.lo[k] = m; boxPiece(p, depth - 1, st); boxPiece(q, depth - 1, st); }

template <class F> static void parallel(int n, int th, F f) { std::atomic<int> k(0); std::vector<std::thread> v;
  for (int t = 0; t < th; t++) v.emplace_back([&] { std::fesetround(FE_UPWARD); for (int i; (i = k++) < n;) f(i); }); for (auto& t : v) t.join(); }

int main(int argc, char** argv) {
  auto rd = [] { double a, b; std::string s, t; std::cin >> s >> t; a = std::strtod(s.c_str(), 0); b = std::strtod(t.c_str(), 0); if (!(a <= b)) { puts("bad input"); exit(2); } return mk(a, b); };
  auto rx = [] { std::string s; std::cin >> s; return std::strtod(s.c_str(), 0); };
  for (I* p : {pa, pb, pc, pk, pg, pe}) for (int i = 0; i < 3; i++) p[i] = rd();
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { pm[i][j] = rd(); nz[i][j] = mag(pm[i][j]) > 0; if (nz[i][j]) { useE[j] = true; if (i != j) useR[i][j] = true; } if (i && j == i - 1) useR[i][j] = true; }
  for (int i = 0; i < 5; i++) ell[i] = I(rx());
  for (int n = 0; n < 4; n++) for (int k = 0; k <= DEG; k++) cpol[n][k] = I(rx());
  UA = rx(); UB = rx(); DEL = rx(); for (double& r : RR) r = rx(); for (double& r : RO) r = rx();
  std::fesetround(FE_UPWARD); { volatile double a = 1.0, b = 1e-30; if (!(a + b > 1.0)) { puts("rounding mode not active"); return 2; } }
  int th = atoi(argv[1]); std::string cmd = argv[2]; Stat st; int dg = std::getenv("DEGREE") ? atoi(std::getenv("DEGREE")) : 4;
  if (cmd == "tube") {                                         // tube N0 PIECES DEPTH [ua ub]
    int n = atoi(argv[3]), dep = atoi(argv[4]); double a = argc > 5 ? atof(argv[5]) : UA, b = argc > 6 ? atof(argv[6]) : UB;
    // breakpoints: 1-DEL and 1+DEL are breakpoints, so each piece lies in one zone
    std::vector<double> c; for (double x : {a, 1 - DEL, 1 + DEL, b}) if (x >= a && x <= b && (c.empty() || x > c.back())) c.push_back(x);
    std::vector<double> g; for (size_t s = 0; s + 1 < c.size(); s++) { int q = max(1, (int)((c[s + 1] - c[s]) / (b - a) * n)); for (int i = 0; i < q; i++) g.push_back(c[s] + (c[s + 1] - c[s]) * i / q); } g.push_back(c.back());
    setupPoly(5, dg); parallel(g.size() - 1, th, [&](int i) { tubePiece(g[i], g[i + 1], dep, st); });
    printf("tube u in [%.4f, %.4f]: %ld pieces proved, %ld failed %s\n", a, b, st.pieces, st.bad, st.why.c_str());
    printf("  u' in [%.6f, %.6f], |w'| <= %.2e %.2e %.2e %.2e, smallest step of u towards 1: %.3e\n", st.umin, st.umax, st.wmax[0], st.wmax[1], st.wmax[2], st.wmax[3], st.drift);
    if (st.hlo <= st.hhi) printf("  centre zone: crossing times in [%.9f, %.9f]\n", st.hlo, st.hhi);
  } else if (cmd == "dp") {                                    // dp PIECES s1 s2 s3 s4
    int n = atoi(argv[3]); double sc[5] = {1, atof(argv[4]), atof(argv[5]), atof(argv[6]), atof(argv[7])};
    std::vector<double> g; for (int i = 0; i < n; i++) g.push_back(1 - DEL + 2 * DEL * i / n); g[0] = 1 - DEL; g.push_back(1 + DEL);
    parallel(n, th, [&](int i) { dpPiece(g[i], g[i + 1], sc, st); });
    printf("contraction on |u-1| <= %.4g: %ld pieces, %ld failed %s, factor <= %.6f\n", DEL, st.pieces, st.bad, st.why.c_str(), st.kappa);
    printf("  crossing times in [%.9f, %.9f], common window [%.9f, %.9f]\n", st.hlo, st.hhi, st.wlo, st.whi);
    if (!(st.kappa < 1) || !(st.wlo < st.hlo && st.hhi < st.whi)) st.bad++;
  } else if (cmd == "box") {                                   // box PRE DEPTH lo1 hi1 ... lo6 hi6
    int pre = atoi(argv[3]), dep = atoi(argv[4]); std::vector<Box> v(1); for (int i = 0; i < 6; i++) { v[0].lo[i] = atof(argv[5 + 2 * i]); v[0].hi[i] = atof(argv[6 + 2 * i]); }
    for (int s = 0; s < pre; s++) { std::vector<Box> w; for (auto& b : v) { int k = 0; for (int i = 1; i < 6; i++) if ((b.hi[i] - b.lo[i]) * SPL[i] > (b.hi[k] - b.lo[k]) * SPL[k]) k = i; double m = 0.5 * (b.lo[k] + b.hi[k]); Box p = b, q = b; p.hi[k] = m; q.lo[k] = m; w.push_back(p); w.push_back(q); } v = w; }
    setupPoly(6, dg); parallel(v.size(), th, [&](int i) { boxPiece(v[i], dep, st); });
    printf("box: %ld pieces proved, %ld failed %s\n  u' in [%.4f, %.4f], |w'| <= %.2e %.2e %.2e %.2e\n", st.pieces, st.bad, st.why.c_str(), st.umin, st.umax, st.wmax[0], st.wmax[1], st.wmax[2], st.wmax[3]);
  }
  return st.bad ? 1 : 0; }
