#include <math.h>
/* S = 1 - sum P J, F = sum L J over the whole past; J = S F. Returns the relative width (max - min) * R of S in two windows and the last S * R. */
void run(int N, int H, const double* P, int L, const double* lam, double dt, double R, double* J, double* out) {
  double a0 = 9, a1 = 0, b0 = 9, b1 = 0, s = 1;                               /* J[0..H) is the past */
  for (int t = H; t < H + N; t++) {
    double f = 0; s = 1;
    int m = t < H ? t : H;
    for (int l = 1; l <= m; l++) s -= P[l] * J[t - l];
    for (int l = 1; l <= L; l++) f += lam[l] * J[t - l];
    if (s < 0) s = 0;
    J[t] = s * (1 - exp(-f * dt)) / dt;                  /* never more infections than susceptibles */
    int k = t - H;
    if (k > .4 * N && k < .5 * N) { a0 = fmin(a0, s); a1 = fmax(a1, s); }
    if (k > .9 * N) { b0 = fmin(b0, s); b1 = fmax(b1, s); }
  }
  out[0] = (a1 - a0) * R; out[1] = (b1 - b0) * R; out[2] = s * R;
}
