// Independent time simulation (no linearisation) of one city with GRADUAL loss of protection.
// Every non-infected person has clock a since the last infection/vaccination and susceptibility sigma(a).
// mode clock:    next booster at a random time V after the last infection or vaccination (hazard table v(a))
// mode calendar: booster dates every M days for each cohort, not moved by infection; cohorts evenly spread
// stdin: mode n steps dt gamma beta y0 kick, then n values sigma, then (clock) n values: booster probability per step
// stdout: every 10th step: time, infected share, doses per person-year
#include <cstdio>
#include <cmath>
#include <vector>
#include <string>
#include <iostream>
using namespace std;
int main() {
  string mode; int n; long steps; double dt, g, beta, y0, kick;
  cin >> mode >> n >> steps >> dt >> g >> beta >> y0 >> kick;
  vector<double> s(n), v(n, 0.0);
  for (auto &q : s) cin >> q;
  if (mode == "clock") for (auto &q : v) cin >> q;
  double rec = g * dt;      // keeps R0 = beta / g exact in discrete time
  vector<double> esc(n);
  if (mode == "clock") {
    // x[k] = density in clock cell k, moved by an offset; start: read from equilibrium-like uniform ageing with infection pressure
    vector<double> x(n, 0.0), nx(n);
    double y = y0, F = beta * y0, tot = 0;
    x[0] = 1; for (int k = 1; k < n; k++) x[k] = x[k-1] * exp(-F * s[k-1] * dt) * (1 - v[k-1]);
    for (double q : x) tot += q;
    for (auto &q : x) q *= (1 - y) / tot;
    y *= kick;
    for (long t = 0; t < steps; t++) {
      F = beta * y; double inf = 0, vac = 0;
      for (int k = 0; k < n; k++) { double e = exp(-F * s[k] * dt), l = x[k] * (1 - e), r = x[k] * e, w = r * v[k]; inf += l; vac += w; nx[k] = r - w; }
      double last = nx[n-1];
      for (int k = n - 1; k > 0; k--) x[k] = nx[k-1];
      x[n-1] += last; x[0] = vac + rec * y;
      y += inf - rec * y;
      if (t % 10 == 0) printf("%.1f %.8g %.6g\n", t * dt, y, vac / dt * 365);
    }
  } else {
    // cohort p is vaccinated when (t + p) % n == 0; x[p][r] = share whose clock started at step r (mod n)
    vector<float> x((size_t)n * n, 0.f), es(2 * n);
    vector<double> yp(n, y0 / n);
    vector<int> since(n);                       // steps since last vaccination
    double F = beta * y0;
    for (int p = 0; p < n; p++) { since[p] = p; x[(size_t)p * n + (n - p) % n] = (1 - y0) / n; }
    // the start state ignores reinfections since the last booster; the transient has to die out first
    for (long t = 0; t < steps; t++) {
      double y = 0; for (double q : yp) y += q;
      if (t == steps / 2) for (int p = 0; p < n; p++) {        // infect a few more, population stays constant
        float *c = &x[(size_t)p * n]; double all = 0, add = (kick - 1) * yp[p];
        for (int r = 0; r < n; r++) all += c[r];
        for (int r = 0; r < n; r++) c[r] *= 1 - add / all;
        yp[p] += add; y += add;
      }
      F = beta * y;
      int now = t % n; double inf = 0, vac = 0;
      for (int a = 0; a < n; a++) esc[a] = 1 - exp(-F * s[a] * dt);
      for (int r = 0; r < n; r++) es[r] = (float)esc[((now - r) % n + n) % n];
      #pragma omp parallel for reduction(+:inf,vac)
      for (int p = 0; p < n; p++) {
        float *c = &x[(size_t)p * n]; float l = 0;
        for (int r = 0; r < n; r++) { float d = c[r] * es[r]; l += d; c[r] -= d; }
        double back = rec * yp[p]; yp[p] += l - back; inf += l;
        if (++since[p] >= n) { double q = 0; for (int r = 0; r < n; r++) { q += c[r]; c[r] = 0; } vac += q; back += q; since[p] = 0; }
        c[(now + 1) % n] += (float)back;
      }
      if (t % 10 == 0) printf("%.1f %.8g %.6g\n", t * dt, y, vac / dt * 365);
    }
  }
}
