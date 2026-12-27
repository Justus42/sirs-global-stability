// Reviewer check of pull request 388 (floating point): do waves appear by themselves?
// zeta = I + D as compartments (no use of P): y infectious stage, left at rate c; Y protected for less than one
// time unit, risk H; Z protected for longer, risk eta.  Force of infection of an infected person R0 rho exp(-rho t).
// control=1: D is a mixture of exponentials (risk g1 with probability 1-exp(-H), else eta) with similar mean.
// start=0: equilibrium with F multiplied by exp(off).  start=1: everybody susceptible except a share off, just infected.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int n, char** a) {
  double c = atof(a[1]), H = atof(a[2]), eta = atof(a[3]), rho = atof(a[4]), R0 = atof(a[5]), off = atof(a[6]);
  long Tend = atol(a[7]); int control = atoi(a[8]), N = atoi(a[9]), start = atoi(a[10]);
  double dt = 1. / N, q = exp(-H), g1 = H / (1 - q);
  double T = 1 / c + (1 - q) / (control ? g1 : H) + q / eta;
  double Fs = (R0 - 1) / T, Js = Fs / R0, ys = Js / c;
  double u[4] = {log(Fs) + off, ys, control ? (1 - q) * Js / g1 : (1 - q) * Js / H, q * Js / eta};
  double past = ys;
  if (start) { u[0] = log(R0 * rho * off); u[1] = off; u[2] = u[3] = 0; past = 0; }
  std::vector<double> hy(N, 0.), hd(N, 0.);
  auto rhs = [&](const double* u, double yd, double* d) {
    double S = 1 - u[1] - u[2] - u[3], J = S * exp(u[0]);
    d[0] = rho * (R0 * S - 1); d[1] = J - c * u[1];
    if (control) { d[2] = (1 - q) * c * u[1] - g1 * u[2]; d[3] = q * c * u[1] - eta * u[3]; }
    else { d[2] = c * u[1] - H * u[2] - q * c * yd; d[3] = q * c * yd - eta * u[3]; }
  };
  printf("c=%g H=%g eta=%g T=%.3f rho=%g R0=%g off=%g start=%d control=%d dt=1/%d\n", c, H, eta, T, rho, R0, off, start, control, N);
  long steps = Tend * N, win = steps / 8; double mx = -1e99, mn = 1e99, sF = 0, sJ = 0, sS = 0, tl = 0, t0 = 0, last = 0, res = 0;
  long m = 0, cr = 0; double k1[4], k2[4], k3[4], k4[4], v[4];
  for (long s = 0; s < steps; s++) {
    int i = s % N, nx = (s + 1) % N;                 // slot i still holds time s-N, slot nx time s+1-N
    double y0 = past, y1 = past, yh = past;
    if (s >= N) {
      y0 = hy[i]; double d0 = hd[i];
      double Y1 = (N == 1) ? u[1] : hy[nx], d1 = hd[nx];
      y1 = Y1; yh = (y0 + y1) / 2 + dt * (d0 - d1) / 8;
    } else if (s == N - 1) y1 = hy[0];
    rhs(u, y0, k1); hy[i] = u[1]; hd[i] = k1[1];
    for (int r = 0; r < 4; r++) v[r] = u[r] + dt / 2 * k1[r]; rhs(v, yh, k2);
    for (int r = 0; r < 4; r++) v[r] = u[r] + dt / 2 * k2[r]; rhs(v, yh, k3);
    for (int r = 0; r < 4; r++) v[r] = u[r] + dt * k3[r]; rhs(v, y1, k4);
    double before = u[0];
    for (int r = 0; r < 4; r++) u[r] += dt / 6 * (k1[r] + 2 * k2[r] + 2 * k3[r] + k4[r]);
    double S = 1 - u[1] - u[2] - u[3], F = exp(u[0]), lF = log(Fs);
    mx = std::max(mx, u[0]); mn = std::min(mn, u[0]);
    if (before < lF && u[0] >= lF) {                 // upward crossing: whole periods only
      double t = s * dt; if (!cr) { t0 = t; sF = sJ = sS = 0; m = 0; }
      else { last = t; res = log(sF / m) + sS / m - log(sJ / m); tl = (last - t0) / cr; }
      cr++;
    }
    sF += F; sJ += S * F; sS += log(S); m++;
    if ((s + 1) % win == 0) {
      printf("  t<=%-6ld ln(F/F*) in [%9.4f, %8.4f]", (s + 1) / N, mn - lF, mx - lF);
      if (mx - mn > 1e-3 && cr > 2) printf("  period %.4f  ln<F>+<ln S>-ln<J> over whole periods %+.3e", tl, res);
      printf("\n"); mx = -1e99; mn = 1e99; cr = 0;
    }
  }
}
