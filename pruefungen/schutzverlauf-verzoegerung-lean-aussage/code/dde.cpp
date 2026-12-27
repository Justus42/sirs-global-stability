// System (6.1) of Enatsu, Nakata, Muroya 2012 with rates for which (6.2) fails and (6.3) fails for the best constants.
// Random rates, delay and start. Heun's method with step h/n, floating point, a hint only. Build: g++ -O3 -fopenmp dde.cpp -o dde
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
struct P { double B, mu, be, al, ga, de, h; double G(double x) const { return x / (1 + al * x); } double N() const { return B / mu; }
  double Is() const { return (N() - (mu + ga) / be) / (1 + al * (mu + ga) / be + ga / (mu + de)); }
  double d1() const { return be * ga / (al * (mu + ga) + be) - mu; }
  double d2() const { double K = al / ((1 + al * N()) * (1 + al * Is())) * (mu + ga) * B / (mu + be * G(N())); return 2 * K + sqrt(4 * K * K + 4 * mu * K); } };
double run(const P& p, mt19937& R, bool size, double T) {   // largest relative distance to the equilibrium in the last tenth
  auto U = [&](double a, double b) { return uniform_real_distribution<>(a, b)(R); };
  double fast = max({p.mu + p.ga, p.mu + p.de, p.mu + p.be * p.G(p.N())}); int n = max(8, (int)ceil(p.h * fast * 20)); double s = p.h / n;
  double M = size ? p.N() : p.N() * exp(U(-2, 2)), a = U(0, 1), b = U(0, 1), I0 = M * a * (R() % 2 ? 1 : 1e-4), Rr = (M - I0) * b, S = M - I0 - Rr;
  vector<double> I(n + 1); double w = U(0, 6); for (int k = 0; k <= n; k++) I[k] = I0 * (1 + .9 * sin(w * (n - k) / n));   // ring buffer, oldest first
  long steps = T / s; double Is = p.Is(), Ss = (p.mu + p.ga) / p.be * (1 + p.al * Is), Rs = p.ga / (p.mu + p.de) * Is, x = I0, err = 0; int o = 0;
  for (long t = 0; t < steps; t++) {
    double g0 = p.be * p.G(I[o]), g1 = p.be * p.G(I[(o + 1) % (n + 1)]);
    auto f = [&](double S, double x, double r, double g, double* d) { d[0] = p.B - p.mu * S - S * g + p.de * r; d[1] = S * g - (p.mu + p.ga) * x; d[2] = p.ga * x - (p.mu + p.de) * r; };
    double k[3], l[3]; f(S, x, Rr, g0, k); f(S + s * k[0], x + s * k[1], Rr + s * k[2], g1, l);
    S += s / 2 * (k[0] + l[0]); x += s / 2 * (k[1] + l[1]); Rr += s / 2 * (k[2] + l[2]); I[o] = x; o = (o + 1) % (n + 1);
    if (t > .9 * steps) err = max({err, fabs(S / Ss - 1), fabs(x / Is - 1), fabs(Rr / Rs - 1)});
  }
  return err;
}
int main() {
  printf("rates of the paper, B = 10:\n  alpha  delta   d1(6.2)   d2(6.3, best constants)\n");
  for (auto [al, de] : {pair{1.1, .003}, {1.1, .0045}, {1.4, .0007}, {.1, .03}, {.1, .01}}) { P p{10, .02, .05, al, .077, de, .1}; printf("  %.1f    %.4f  %.5f   %.5f  %s\n", al, de, p.d1(), p.d2(), de <= p.d1() && de >= p.d2() ? "both fail" : "covered by the paper"); }
  double top = 0; for (double al = .001; al < 2; al += .001) for (double de = 0; de < .06; de += .0001) { P p{10, .02, .05, al, .077, de, .1}; if (de <= p.d1() && de >= p.d2()) top = max(top, al); }
  printf("  largest alpha on a grid for which some delta makes both fail: %.3f\n", top);
  for (bool size : {true, false}) { int N = 400; vector<double> e(N), f(N);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < N; i++) { mt19937 R(i + 1); auto U = [&](double a, double b) { return uniform_real_distribution<>(a, b)(R); }; P p;
      do { p = {1, exp(U(-6, -1)), exp(U(-3, 3)), exp(U(-6, 2)), exp(U(-3, 1)), exp(U(-6, 0)), exp(U(-2, 3))}; p.B = p.mu * exp(U(-1, 4)); }
      while (!(p.be * p.N() / (p.mu + p.ga) > 1.1 && p.de <= p.d1() && p.de >= p.d2()));
      e[i] = run(p, R, size, 30 / min(p.mu, p.mu + p.de) + 300); }
    int ok = 0; double w = 0; for (double x : e) ok += x < .01, w = max(w, x);
    printf("%s: %d random cases in which both conditions fail, %d within 1%% of the equilibrium, largest distance %.1e\n", size ? "size B/mu at the start" : "another size at the start", N, ok, w); for (int i = 0; i < N; i++) if (!(e[i] < .01)) printf("   case %d: %.2e\n", i, e[i]); }
}
