// System (6.1) of Enatsu, Nakata, Muroya 2012, rates for which (6.2) and (6.3) with the best constants both fail. Starts at
// relative distance at most z from the equilibrium (S, R, and I on all of [-h, 0]), so also with another size of the population.
// Prints the largest relative distance at any later time, divided by z. Floating point, a hint only. Build: g++ -O3 -fopenmp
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
void run(const P& p, unsigned seed, double z, double T, double& top, double& end) {
  mt19937 R(seed); auto U = [&](double a, double b) { return uniform_real_distribution<>(a, b)(R); };
  double fast = max({p.mu + p.ga, p.mu + p.de, p.mu + p.be * p.G(p.N())}); int n = max(8, (int)ceil(p.h * fast * 20)); double s = p.h / n;
  double Is = p.Is(), Ss = (p.mu + p.ga) / p.be * (1 + p.al * Is), Rs = p.ga / (p.mu + p.de) * Is;
  // distances relative to the size of the population, as the paper counts people
  double M = p.N(), S = Ss + z * M * U(-1, 1) * min(1., Ss / M / z), r = Rs + z * M * U(-1, 1) * min(1., Rs / M / z), w = U(0, 60), f = U(0, 6), am = min(z * M, Is) * U(.2, 1);
  vector<double> I(n + 1); for (int k = 0; k <= n; k++) I[k] = Is + am * sin(w * k / n + f); double x = I[n]; int o = 0; top = end = 0; long steps = T / s;
  for (long t = 0; t < steps; t++) {
    double g0 = p.be * p.G(I[o]), g1 = p.be * p.G(I[(o + 1) % (n + 1)]);
    auto F = [&](double S, double x, double r, double g, double* d) { d[0] = p.B - p.mu * S - S * g + p.de * r; d[1] = S * g - (p.mu + p.ga) * x; d[2] = p.ga * x - (p.mu + p.de) * r; };
    double k[3], l[3]; F(S, x, r, g0, k); F(S + s * k[0], x + s * k[1], r + s * k[2], g1, l);
    S += s / 2 * (k[0] + l[0]); x += s / 2 * (k[1] + l[1]); r += s / 2 * (k[2] + l[2]); I[o] = x; o = (o + 1) % (n + 1);
    double e = max({fabs(S - Ss), fabs(x - Is), fabs(r - Rs)}) / M / z; top = max(top, e); if (t > .9 * steps) end = max(end, e);
  }
}
int main() {
  int N = 400;
  for (double z : {1e-2, 1e-4, 1e-6}) { vector<double> a(N), b(N);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < N; i++) { mt19937 R(i + 1); auto U = [&](double a, double b) { return uniform_real_distribution<>(a, b)(R); }; P p;
      do { p = {1, exp(U(-6, -1)), exp(U(-3, 3)), exp(U(-6, 2)), exp(U(-3, 1)), exp(U(-6, 0)), exp(U(-2, 3))}; p.B = p.mu * exp(U(-1, 4)); }
      while (!(p.be * p.N() / (p.mu + p.ga) > 1.1 && p.de <= p.d1() && p.de >= p.d2()));
      run(p, i + 1000, z, 20 / p.mu + 300, a[i], b[i]); }
    printf("start within %.0e: largest distance later / distance at the start at most %.2f, at the end %.1e (%d cases)\n", z, *max_element(a.begin(), a.end()), *max_element(b.begin(), b.end()), N); }
}
