// Nonlinear delay system of counterexample.py (part 3). Heun steps, delays are multiples of the time step.
// Output: growth rate and angular frequency of log(y/y*) fitted to its maxima.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc, char** argv) {
  const double D = atof(argv[1]), dt = atof(argv[2]), g = 1 / D, r = .1, F = 10;
  const double s1 = .2, s2 = .25, h1 = 1, h2 = 1.1;
  const long n1 = lround(h1 / dt), n2 = lround(h2 / dt), n = lround(240 / dt);
  // equilibrium, first scaled to B = 1
  double q1 = r + s1 * F, q2 = r + s2 * F, q3 = r + F;
  double J1 = exp(-q1 * h1), J2 = J1 * exp(-q2 * h2);
  double X1 = (1 - J1) / q1, X2 = (J1 - J2) / q2, X3 = J2 / q3, S = s1 * X1 + s2 * X2 + X3;
  double y = F * S / g, N = X1 + X2 + X3 + y;
  const double B0 = 1 / N, beta = F * N / y;
  X1 /= N; X2 /= N; X3 /= N; y /= N; J1 /= N;
  const double ys = y;
  std::vector<double> B(n + n1 + n2 + 2, B0), J(n + n1 + n2 + 2, J1), Y(n + n1 + n2 + 2);
  const long o = n1 + n2;                       // index of time 0
  for (long i = 0; i <= o; i++) Y[i] = (i - o) * dt * ys;
  y *= 1 + 1e-10; X3 -= 1e-10 * ys;
  B[o] = g * y + r * (X1 + X2 + X3);
  auto j1 = [&](long i) { return B[i - n1] * exp(-r * h1 - s1 * beta * (Y[i] - Y[i - n1])); };
  auto j2 = [&](long i) { return J[i - n2] * exp(-r * h2 - s2 * beta * (Y[i] - Y[i - n2])); };
  J[o] = j1(o);
  std::vector<double> tm, am;
  double l2 = 0, l1 = 0;
  for (long i = o; i < o + n; i++) {
    auto rhs = [&](long k, double x1, double x2, double x3, double yy, double* d) {
      double b = beta * yy, a = J[k], c = j2(k), S = s1 * x1 + s2 * x2 + x3;
      d[0] = B[k] - a - (r + s1 * b) * x1;
      d[1] = a - c - (r + s2 * b) * x2;
      d[2] = c - (r + b) * x3;
      d[3] = (beta * S - g) * yy;
    };
    double a[4], b[4];
    rhs(i, X1, X2, X3, y, a);
    double p1 = X1 + dt * a[0], p2 = X2 + dt * a[1], p3 = X3 + dt * a[2], py = y + dt * a[3];
    Y[i + 1] = Y[i] + dt * (y + py) / 2;
    B[i + 1] = g * py + r * (p1 + p2 + p3);
    J[i + 1] = j1(i + 1);
    rhs(i + 1, p1, p2, p3, py, b);
    X1 += dt * (a[0] + b[0]) / 2; X2 += dt * (a[1] + b[1]) / 2; X3 += dt * (a[2] + b[2]) / 2;
    const double yn = y + dt * (a[3] + b[3]) / 2;
    Y[i + 1] = Y[i] + dt * (y + yn) / 2;
    y = yn;
    B[i + 1] = g * y + r * (X1 + X2 + X3);
    J[i + 1] = j1(i + 1);
    double l = log(y / ys);
    if (l > .1) break;
    if (l1 > l2 && l1 >= l && l1 > 1e-12) { tm.push_back((i - o) * dt); am.push_back(l1); }
    l2 = l1; l1 = l;
  }
  // fit log(maximum) against time while the disturbance is small but has grown 10000-fold
  double n0 = 0, st = 0, sa = 0, stt = 0, sta = 0, tf = 0, tl = 0;
  for (size_t i = 0; i < tm.size(); i++)
    if (am[i] > 1e-6 && am[i] < 1e-2) {
      double a = log(am[i]);
      if (!n0) tf = tm[i];
      tl = tm[i]; n0++; st += tm[i]; sa += a; stt += tm[i] * tm[i]; sta += tm[i] * a;
    }
  printf("%.6f %.4f\n", (n0 * sta - st * sa) / (n0 * stt - st * st), 2 * M_PI * (n0 - 1) / (tl - tf));
}
